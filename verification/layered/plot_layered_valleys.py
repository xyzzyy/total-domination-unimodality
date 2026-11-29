"""Generate a 3-panel SVG plot of the strict valleys for the 6,580-, 6,685-,
and 6,790-vertex hub-free layered counterexamples directly from their exact
certificate files cert_{6580,6685,6790}.json.
"""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT_PATH = HERE.parents[1] / "paper" / "layered_valleys.svg"


def load_profile(order: int, label: str):
    data = json.loads((HERE / f"cert_{order}.json").read_text())
    np = data["normalized_plot"]
    k_min = np["first_index"]
    ratios = [float(x) for x in np["coefficients"]]
    k_max = k_min + len(ratios) - 1
    p1, vk, p2 = data["peak_valley_peak"]
    return {
        "order": order,
        "edges": data["edge_count"],
        "max_deg": data["maximum_degree"],
        "label": label,
        "k_min": k_min,
        "k_max": k_max,
        "p1": p1,
        "vk": vk,
        "p2": p2,
        "ratios": ratios,
    }


def make_svg(profiles, out_path: Path):
    W, H = 900, 300
    top_y, bot_y = 46, 244
    panel_w = 242
    xs = [64, 354, 644]

    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        "<defs><style>",
        '  .title { font-family: "Helvetica Neue", Helvetica, Arial, sans-serif; font-size: 11px; font-weight: 600; fill: #1a1a2e; }',
        '  .axis-label { font-family: "Helvetica Neue", Helvetica, Arial, sans-serif; font-size: 10.5px; fill: #333; }',
        '  .tick { font-family: "Helvetica Neue", Helvetica, Arial, sans-serif; font-size: 9px; fill: #555; }',
        '  .annot { font-family: "Helvetica Neue", Helvetica, Arial, sans-serif; font-size: 8.8px; font-weight: 600; }',
        '  .grid { stroke: #e5e7eb; stroke-width: 0.8; stroke-dasharray: 2,2; }',
        '  .axis { stroke: #374151; stroke-width: 1.1; fill: none; }',
        "</style></defs>",
        f'<rect width="{W}" height="{H}" fill="#ffffff"/>',
    ]

    for prof, x0 in zip(profiles, xs):
        x1 = x0 + panel_w
        k_min, k_max = prof["k_min"], prof["k_max"]
        ratios = prof["ratios"]
        y_min = min(ratios)
        y_max = max(ratios)
        span = y_max - y_min
        ymin_plot = y_min - span * 0.14
        ymax_plot = y_max + span * 0.22

        def sx(k):
            return x0 + (k - k_min) / (k_max - k_min) * (x1 - x0)

        def sy(r):
            return bot_y - (r - ymin_plot) / (ymax_plot - ymin_plot) * (bot_y - top_y)

        title = f'{prof["label"]}: n = {prof["order"]:,}, Δ = {prof["max_deg"]}'
        lines.append(f'<text x="{(x0 + x1) / 2:.1f}" y="24" text-anchor="middle" class="title">{title}</text>')

        for t_i in range(5):
            rv = ymin_plot + (ymax_plot - ymin_plot) * t_i / 4
            yy = sy(rv)
            lines.append(f'<line x1="{x0}" y1="{yy:.1f}" x2="{x1}" y2="{yy:.1f}" class="grid"/>')
            lines.append(f'<text x="{x0 - 5}" y="{yy + 3.0:.1f}" text-anchor="end" class="tick">{rv:.4f}</text>')

        y1 = sy(1.0)
        lines.append(
            f'<line x1="{x0}" y1="{y1:.1f}" x2="{x1}" y2="{y1:.1f}" '
            'stroke="#dc2626" stroke-width="0.9" stroke-dasharray="4,3" opacity="0.7"/>'
        )

        step = 10 if (k_max - k_min) <= 42 else 15
        first_tick = ((k_min + step - 1) // step) * step
        for kv in range(first_tick, k_max + 1, step):
            xx = sx(kv)
            lines.append(f'<line x1="{xx:.1f}" y1="{top_y}" x2="{xx:.1f}" y2="{bot_y}" class="grid"/>')
            lines.append(f'<text x="{xx:.1f}" y="{bot_y + 13}" text-anchor="middle" class="tick">{kv:,}</text>')

        pts = [f"{sx(k_min + idx):.2f},{sy(r):.2f}" for idx, r in enumerate(ratios)]
        fill_pts = f"{x0:.2f},{bot_y:.2f} " + " ".join(pts) + f" {x1:.2f},{bot_y:.2f}"
        lines.append(f'<polygon points="{fill_pts}" fill="#2563eb" opacity="0.08"/>')
        lines.append(f'<polyline points="{" ".join(pts)}" fill="none" stroke="#1d4ed8" stroke-width="2.0"/>')

        p1, vk, p2 = prof["p1"], prof["vk"], prof["p2"]
        xp1, yp1 = sx(p1), sy(ratios[p1 - k_min])
        xv, yv = sx(vk), sy(ratios[vk - k_min])
        xp2, yp2 = sx(p2), sy(ratios[p2 - k_min])

        lines.append(f'<circle cx="{xp1:.2f}" cy="{yp1:.2f}" r="3.4" fill="#059669" stroke="#fff" stroke-width="1"/>')
        lines.append(f'<circle cx="{xv:.2f}" cy="{yv:.2f}" r="3.6" fill="#dc2626" stroke="#fff" stroke-width="1"/>')
        lines.append(f'<circle cx="{xp2:.2f}" cy="{yp2:.2f}" r="3.4" fill="#059669" stroke="#fff" stroke-width="1"/>')

        lines.append(f'<text x="{xp1:.1f}" y="{yp1 - 8:.1f}" text-anchor="middle" class="annot" fill="#047857">{p1:,}</text>')
        lines.append(f'<text x="{xp2:.1f}" y="{yp2 - 8:.1f}" text-anchor="middle" class="annot" fill="#047857">{p2:,}</text>')
        lines.append(f'<text x="{xv:.1f}" y="{yv + 14:.1f}" text-anchor="middle" class="annot" fill="#b91c1c">{vk:,}</text>')

        lines.append(f'<rect x="{x0}" y="{top_y}" width="{x1 - x0}" height="{bot_y - top_y}" class="axis"/>')
        lines.append(
            f'<text x="{(x0 + x1) / 2:.1f}" y="{bot_y + 32}" text-anchor="middle" class="axis-label">'
            'Cardinality <tspan font-style="italic">k</tspan></text>'
        )

    ymid = (top_y + bot_y) / 2
    lines.append(
        f'<text x="15" y="{ymid:.1f}" text-anchor="middle" transform="rotate(-90 15 {ymid:.1f})" class="axis-label">'
        'Normalized count  '
        '<tspan font-style="italic">d</tspan><tspan dy="2.6" font-size="7.6px" font-style="italic">t</tspan><tspan dy="-2.6">(<tspan font-style="italic">L</tspan>, <tspan font-style="italic">k</tspan>) / </tspan>'
        '<tspan font-style="italic">d</tspan><tspan dy="2.6" font-size="7.6px" font-style="italic">t</tspan><tspan dy="-2.6">(<tspan font-style="italic">L</tspan>, <tspan font-style="italic">j</tspan>)</tspan>'
        "</text>"
    )
    lines.append("</svg>")
    out_path.write_text("\n".join(lines))
    print(f"Wrote {out_path}")


if __name__ == "__main__":
    profs = [
        load_profile(6580, "A. L₁"),
        load_profile(6685, "B. L₂"),
        load_profile(6790, "C. L₃"),
    ]
    make_svg(profs, OUT_PATH)

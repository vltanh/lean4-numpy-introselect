"""Render the README figure from the power-of-two rows of decreasing.csv."""

import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def figure():
    with (ROOT / "experiments/decreasing.csv").open() as source:
        rows = [{k: int(v) for k, v in row.items()} for row in csv.DictReader(source)]
    samples = [row for row in rows if row["n"].bit_count() == 1]
    powers = [row["n"].bit_length() - 1 for row in samples]
    xs = [52 + 684 * (p - powers[0]) / (powers[-1] - powers[0]) for p in powers]

    svg = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 980 338" role="img">',
           '<title>Comparisons per key on decreasing input</title>',
           '<rect width="980" height="338" fill="#fff" rx="10"/>',
           '<g font-family="DejaVu Sans, sans-serif" font-size="16" fill="#34485a">',
           '<text x="24" y="32" font-size="19" font-weight="bold">Comparisons per key</text>',
           '<text x="950" y="32" text-anchor="end">Decreasing input</text>']
    for level in range(0, 51, 10):
        y = 282 - 4.4 * level
        svg.append(f'<path d="M52 {y}H736" stroke="#d6dfe5"/>')
        svg.append(f'<text x="40" y="{y + 5}" text-anchor="end">{level}</text>')
    for x, p in zip(xs, powers):
        svg.append(f'<text x="{x:g}" y="315" text-anchor="middle">2'
                   f'<tspan dy="-6" font-size="12">{p}</tspan></text>')
    svg.append('<text x="760" y="315">Array length</text>')

    for key, label, color in [
        ("quantile50", "Quantile at 0.5", "#a23e12"),
        ("minimum_and_ordinary", "Quantile prefix", "#74539b"),
        ("median", "Median", "#006e72"),
    ]:
        values = [row[key] / row["n"] for row in samples]
        ys = [282 - 4.4 * v for v in values]
        points = " ".join(f"{x:g},{y:.2f}" for x, y in zip(xs, ys))
        dash = ' stroke-dasharray="7 5"' if key == "minimum_and_ordinary" else ""
        svg.append(f'<polyline points="{points}" fill="none" stroke="{color}" '
                   f'stroke-width="3"{dash}/>')
        for x, y in zip(xs, ys):
            svg.append(f'<circle cx="{x:g}" cy="{y:.2f}" r="4.5" fill="{color}"/>')
        svg.append(f'<text x="760" y="{ys[-1] + 6:.2f}" fill="{color}" font-weight="bold">'
                   f'{label}</text>')
        svg.append(f'<text x="950" y="{ys[-1] + 6:.2f}" fill="{color}" text-anchor="end">'
                   f'{values[-1]:.2f}</text>')
    return "\n".join([*svg, "</g>", "</svg>", ""])


if __name__ == "__main__":
    print(figure(), end="")

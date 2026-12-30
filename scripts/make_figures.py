#!/usr/bin/env python3
"""
Generate publication-grade summary figure figures/moqls_landscape.png.

Panel A: Four pairwise LU + party-permutation inequivalent all-nonclassical 3-MOQLS(12)
         witnesses (per-square projective ray counts and exact 16/25 overlap multisets).
Panel B: Updated existence landscape across orders v = 4..23 for Han et al. Theorem 3.8
         (nonclassical 3-MOQLS(v)) and weak/strong idempotent 2-MOQLS(v).

Generates a clean self-contained SVG and renders high-resolution PNG via ImageMagick
(`magick`) or headless Chrome. Zero bare asserts; optimization-safe under `python3 -O`.
"""

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT_PNG = ROOT / "figures" / "moqls_landscape.png"


def build_svg():
    W, H = 1600, 960
    # Palette (colorblind-friendly muted scientific palette)
    BG = "#FFFFFF"
    CARD_BG = "#F8FAFC"
    BORDER = "#CBD5E1"
    TEXT = "#0F172A"
    MUTED = "#475569"
    GRID = "#E2E8F0"

    C_SQ1 = "#1D4ED8"   # Deep blue
    C_SQ2 = "#0F766E"   # Teal
    C_SQ3 = "#B45309"   # Amber-ochre

    # Status tile colors for Panel B
    ST_IMPOS = "#CBD5E1"      # Slate gray: Impossible
    ST_OPEN = "#FEE2E2"       # Soft coral-red: Open
    ST_OPEN_BD = "#DC2626"
    ST_PRIOR = "#DBEAFE"      # Soft blue: Prior literature
    ST_PRIOR_BD = "#2563EB"
    ST_COR = "#CCFBF1"        # Soft teal: Unified Thm (ZFT/Han) + witness here
    ST_COR_BD = "#0D9488"
    ST_NEW = "#1E3A8A"        # Deep navy: New / first published here (headline)
    ST_BASE = "#FEF3C7"       # Soft amber: First published baseline / explicit strong
    ST_BASE_BD = "#D97706"

    svg = []
    svg.append(
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">'
    )
    svg.append("<style>")
    svg.append(
        "text { font-family: 'Helvetica Neue', Helvetica, Arial, sans-serif; fill: #0F172A; }"
    )
    svg.append(".title { font-size: 24px; font-weight: 700; }")
    svg.append(".subtitle { font-size: 14px; fill: #475569; }")
    svg.append(".panel-title { font-size: 18px; font-weight: 700; }")
    svg.append(".panel-sub { font-size: 13px; fill: #475569; }")
    svg.append(".axis-lbl { font-size: 13px; font-weight: 600; fill: #334155; }")
    svg.append(".tick { font-size: 12px; fill: #475569; }")
    svg.append(".val { font-size: 12px; font-weight: 700; fill: #0F172A; }")
    svg.append(".mono { font-family: Menlo, Monaco, 'Courier New', monospace; font-size: 12px; }")
    svg.append(".cell-txt { font-size: 11px; font-weight: 700; text-anchor: middle; }")
    svg.append(".legend-txt { font-size: 12px; fill: #1E293B; }")
    svg.append("</style>")

    # Background
    svg.append(f'<rect x="0" y="0" width="{W}" height="{H}" fill="{BG}"/>')

    # Main Title Banner
    svg.append(
        f'<text x="48" y="46" class="title">All-Nonclassical 3-MOQLS(12) and Updated Small-Order MOQLS Existence Landscape</text>'
    )
    svg.append(
        f'<text x="48" y="70" class="subtitle">Exact rational witnesses (D = 5), Lemma F / 4-copy LU separation, and unified v &gt;= 9 strong idempotent existence (status as of 2026-12-30)</text>'
    )

    # =========================================================================
    # PANEL A: 4 Inequivalent All-Nonclassical 3-MOQLS(12) Witnesses (Top)
    # =========================================================================
    px, py, pw, ph = 48, 92, 1504, 385
    svg.append(
        f'<rect x="{px}" y="{py}" width="{pw}" height="{ph}" rx="10" fill="{CARD_BG}" stroke="{BORDER}" stroke-width="1.5"/>'
    )
    svg.append(
        f'<text x="{px + 24}" y="{py + 32}" class="panel-title">A. Four Pairwise LU + Party-Permutation Inequivalent All-Nonclassical 3-MOQLS(12) Witnesses</text>'
    )
    svg.append(
        f'<text x="{px + 24}" y="{py + 53}" class="panel-sub">Every square strictly exceeds the classical ceiling (12 rays); distinct sorted 16/25-overlap multisets separate all 6 pairs via Lemma F</text>'
    )

    # Left sub-area: Grouped bar chart of projective ray counts
    cx0, cy0 = px + 88, py + 94
    cw, ch = 720, 214
    y_max = 30

    def y_pos(v):
        return cy0 + ch - (v / y_max) * ch

    # Horizontal grid lines
    for yv in [0, 6, 12, 18, 24, 30]:
        yy = y_pos(yv)
        stroke = "#64748B" if yv == 12 else GRID
        dash = ' stroke-dasharray="6,4"' if yv == 12 else ""
        sw = "1.8" if yv == 12 else "1"
        svg.append(
            f'<line x1="{cx0}" y1="{yy:.1f}" x2="{cx0 + cw}" y2="{yy:.1f}" stroke="{stroke}" stroke-width="{sw}"{dash}/>'
        )
        svg.append(
            f'<text x="{cx0 - 12}" y="{yy + 4:.1f}" text-anchor="end" class="tick">{yv}</text>'
        )

    # Axes
    svg.append(
        f'<line x1="{cx0}" y1="{cy0}" x2="{cx0}" y2="{cy0 + ch}" stroke="#475569" stroke-width="1.5"/>'
    )
    svg.append(
        f'<line x1="{cx0}" y1="{cy0 + ch}" x2="{cx0 + cw}" y2="{cy0 + ch}" stroke="#475569" stroke-width="1.5"/>'
    )
    svg.append(
        f'<text x="{cx0 - 52}" y="{cy0 + ch / 2:.1f}" transform="rotate(-90 {cx0 - 52} {cy0 + ch / 2:.1f})" text-anchor="middle" class="axis-lbl">Distinct Projective Rays</text>'
    )

    triples = [
        ("balanced_24_20_20", [24, 20, 20], "(384, 256, 256)", "Multi-pair switch"),
        ("peak_24_24_16", [24, 24, 16], "(384, 384, 128)", "Multi-pair switch"),
        ("sym_14_14_14", [14, 14, 14], "(64, 64, 64)", "Minimal switch"),
        ("z6_14_14_14", [14, 14, 14], "(72, 72, 64)", "Z_6-invariant SAT"),
    ]
    colors = [C_SQ1, C_SQ2, C_SQ3]
    group_w = cw / len(triples)
    bar_w = 34
    gap = 6

    for idx, (label, rays, ov, method) in enumerate(triples):
        gx = cx0 + idx * group_w + (group_w - (3 * bar_w + 2 * gap)) / 2
        for k, rval in enumerate(rays):
            bx = gx + k * (bar_w + gap)
            by = y_pos(rval)
            bh = cy0 + ch - by
            svg.append(
                f'<rect x="{bx:.1f}" y="{by:.1f}" width="{bar_w}" height="{bh:.1f}" rx="3" fill="{colors[k]}"/>'
            )
            svg.append(
                f'<text x="{bx + bar_w / 2:.1f}" y="{by - 6:.1f}" text-anchor="middle" class="val">{rval}</text>'
            )
        center_x = cx0 + (idx + 0.5) * group_w
        svg.append(
            f'<text x="{center_x:.1f}" y="{cy0 + ch + 22}" text-anchor="middle" class="mono" style="font-weight:700;">{label}</text>'
        )
        svg.append(
            f'<text x="{center_x:.1f}" y="{cy0 + ch + 40}" text-anchor="middle" class="tick">{method}</text>'
        )

    # Bar chart legend (top of chart, includes dashed classical limit swatch)
    lx, ly = cx0 + 8, py + 70
    for k, sq_lbl in enumerate(["Square 1", "Square 2", "Square 3"]):
        rx = lx + k * 105
        svg.append(f'<rect x="{rx}" y="{ly}" width="14" height="12" rx="2" fill="{colors[k]}"/>')
        svg.append(f'<text x="{rx + 20}" y="{ly + 10}" class="legend-txt">{sq_lbl}</text>')
    clx = lx + 330
    svg.append(
        f'<line x1="{clx}" y1="{ly + 6}" x2="{clx + 28}" y2="{ly + 6}" stroke="#64748B" stroke-width="2" stroke-dasharray="6,4"/>'
    )
    svg.append(
        f'<text x="{clx + 35}" y="{ly + 10}" class="legend-txt" style="fill:#475569;font-weight:600;">Classical limit (n = 12 rays)</text>'
    )

    # Right sub-area: Exact Lemma F Separation Certificate Table
    tx, ty, tw, th = px + 846, py + 84, 632, 268
    svg.append(
        f'<rect x="{tx}" y="{ty}" width="{tw}" height="{th}" rx="8" fill="#FFFFFF" stroke="{BORDER}" stroke-width="1.2"/>'
    )
    svg.append(
        f'<rect x="{tx}" y="{ty}" width="{tw}" height="38" rx="8" fill="#EFF6FF"/>'
    )
    svg.append(
        f'<rect x="{tx}" y="{ty + 28}" width="{tw}" height="10" fill="#EFF6FF"/>'
    )
    svg.append(
        f'<line x1="{tx}" y1="{ty + 38}" x2="{tx + tw}" y2="{ty + 38}" stroke="{BORDER}" stroke-width="1"/>'
    )
    svg.append(
        f'<text x="{tx + 16}" y="{ty + 24}" class="axis-lbl">Witness (m12_t3_allnc_*)</text>'
    )
    svg.append(
        f'<text x="{tx + 258}" y="{ty + 24}" class="axis-lbl">Rays</text>'
    )
    svg.append(
        f'<text x="{tx + 368}" y="{ty + 24}" class="axis-lbl">16/25 Overlap Pairs</text>'
    )
    svg.append(
        f'<text x="{tx + 540}" y="{ty + 24}" class="axis-lbl">Transv.</text>'
    )

    row_h = 44
    for idx, (label, rays, ov, _) in enumerate(triples):
        ry = ty + 38 + idx * row_h
        if idx % 2 == 1:
            svg.append(f'<rect x="{tx + 1}" y="{ry}" width="{tw - 2}" height="{row_h}" fill="#F8FAFC"/>')
        svg.append(
            f'<line x1="{tx}" y1="{ry + row_h}" x2="{tx + tw}" y2="{ry + row_h}" stroke="#E2E8F0" stroke-width="1"/>'
        )
        svg.append(
            f'<text x="{tx + 16}" y="{ry + 27}" class="mono" style="font-weight:700;">{label}</text>'
        )
        svg.append(
            f'<text x="{tx + 258}" y="{ry + 27}" class="mono">[{rays[0]}, {rays[1]}, {rays[2]}]</text>'
        )
        svg.append(
            f'<text x="{tx + 368}" y="{ry + 27}" class="mono" style="fill:#1D4ED8;font-weight:700;">{ov}</text>'
        )
        svg.append(
            f'<text x="{tx + 540}" y="{ry + 27}" class="mono">0 Q / 0 C</text>'
        )

    # Bottom summary note inside table box
    ny = ty + 38 + 4 * row_h + 22
    svg.append(
        f'<text x="{tx + 16}" y="{ny}" style="font-size:12px;fill:#334155;">• All 4 sorted overlap multisets are pairwise distinct -> 6/6 pairs LU + party-perm inequivalent.</text>'
    )
    svg.append(
        f'<text x="{tx + 16}" y="{ny + 19}" style="font-size:12px;fill:#334155;">• Lies above Theorem C abelian group ceiling (t &lt;= 2) and outside 1-step McKay switching (0/60).</text>'
    )

    # =========================================================================
    # PANEL B: Updated Existence Landscape for v = 4..23 (Bottom)
    # =========================================================================
    bx, by, bw, bh = 48, 496, 1504, 434
    svg.append(
        f'<rect x="{bx}" y="{by}" width="{bw}" height="{bh}" rx="10" fill="{CARD_BG}" stroke="{BORDER}" stroke-width="1.5"/>'
    )
    svg.append(
        f'<text x="{bx + 24}" y="{by + 32}" class="panel-title">B. Updated Small-Order Existence Landscape (v = 4..23): Han et al. Theorem 3.8 and Idempotent 2-MOQLS(v)</text>'
    )
    svg.append(
        f'<text x="{bx + 24}" y="{by + 53}" class="panel-sub">Unified proof closes strong all-nonclassical 2-idempotent MOQLS(v) for every v &gt;= 9; only v = 7 (weak/strong) and v = 8 (strong) remain open</text>'
    )

    orders = list(range(4, 24))  # 20 orders: 4..23
    gx0 = bx + 265
    gy0 = by + 98
    cell_w = 57
    cell_h = 58
    cgx = 3
    cgy = 14

    # Column headers (v = 4..23)
    svg.append(
        f'<text x="{bx + 24}" y="{gy0 - 14}" class="axis-lbl">Problem / Regime</text>'
    )
    for idx, v in enumerate(orders):
        x = gx0 + idx * (cell_w + cgx)
        svg.append(
            f'<text x="{x + cell_w / 2:.1f}" y="{gy0 - 14}" text-anchor="middle" class="axis-lbl">v={v}</text>'
        )

    def draw_tile(col_idx, row_idx, fill, stroke, txt_color, line1, line2=""):
        x = gx0 + col_idx * (cell_w + cgx)
        y = gy0 + row_idx * (cell_h + cgy)
        svg.append(
            f'<rect x="{x}" y="{y}" width="{cell_w}" height="{cell_h}" rx="6" fill="{fill}" stroke="{stroke}" stroke-width="1.5"/>'
        )
        if line2:
            svg.append(
                f'<text x="{x + cell_w / 2:.1f}" y="{y + 25}" class="cell-txt" style="fill:{txt_color};">{line1}</text>'
            )
            svg.append(
                f'<text x="{x + cell_w / 2:.1f}" y="{y + 42}" style="font-size:10px;font-weight:600;text-anchor:middle;fill:{txt_color};">{line2}</text>'
            )
        else:
            svg.append(
                f'<text x="{x + cell_w / 2:.1f}" y="{y + 34}" class="cell-txt" style="fill:{txt_color};">{line1}</text>'
            )

    # Row labels
    row_meta = [
        ("3-MOQLS(v)", "Han Thm 3.8 (>= 1 NC)"),
        ("2-Idem MOQLS(v)", "Weak (>= 1 NC square)"),
        ("2-Idem MOQLS(v)", "Strong (ALL 2/2 NC)"),
    ]
    for ridx, (rtitle, rsub) in enumerate(row_meta):
        ry = gy0 + ridx * (cell_h + cgy)
        svg.append(f'<text x="{bx + 24}" y="{ry + 25}" class="axis-lbl">{rtitle}</text>')
        svg.append(f'<text x="{bx + 24}" y="{ry + 43}" class="tick">{rsub}</text>')

    # Populate Row 0: 3-MOQLS(v) (Han et al. Thm 3.8)
    for idx, v in enumerate(orders):
        if v in (4, 5, 6, 7):
            mval = "M=1" if v <= 6 else "M=2"
            draw_tile(idx, 0, ST_IMPOS, "#94A3B8", "#334155", "Impos.", mval)
        elif v == 8:
            draw_tile(idx, 0, ST_PRIOR, ST_PRIOR_BD, "#1E40AF", "Exists", "ORSI/HL")
        elif v in (9, 11, 13):
            draw_tile(idx, 0, ST_PRIOR, ST_PRIOR_BD, "#1E40AF", "Exists", "BS26")
        elif v in (10, 14):
            draw_tile(idx, 0, ST_OPEN, ST_OPEN_BD, "#991B1B", "OPEN", "t=3")
        elif v == 12:
            draw_tile(idx, 0, ST_NEW, "#1E3A8A", "#FFFFFF", "3/3 NC", "4x here")
        elif v == 15:
            draw_tile(idx, 0, ST_BASE, ST_BASE_BD, "#92400E", "1/4 NC", "here*")
        elif v == 20:
            draw_tile(idx, 0, ST_COR, ST_COR_BD, "#115E59", "Han+A", "3/3 id")
        else:
            draw_tile(idx, 0, ST_PRIOR, ST_PRIOR_BD, "#1E40AF", "Exists", "Han25")

    # Populate Row 1: 2-Idem Weak (>= 1 NC)
    for idx, v in enumerate(orders):
        if v in (4, 5, 6):
            why = "Han3.2" if v <= 5 else "M=1"
            draw_tile(idx, 1, ST_IMPOS, "#94A3B8", "#334155", "Impos.", why)
        elif v == 7:
            draw_tile(idx, 1, ST_OPEN, ST_OPEN_BD, "#991B1B", "OPEN", "0/84 F7")
        elif v == 8:
            draw_tile(idx, 1, ST_PRIOR, ST_PRIOR_BD, "#1E40AF", "Weak", "ORSI/HL")
        elif v in (9, 11, 19, 23):
            draw_tile(idx, 1, ST_PRIOR, ST_PRIOR_BD, "#1E40AF", "BS C7", "+2/2")
        elif v in (10, 12, 14, 15, 18):
            draw_tile(idx, 1, ST_COR, ST_COR_BD, "#115E59", "Exists", "2/2")
        else:
            draw_tile(idx, 1, ST_PRIOR, ST_PRIOR_BD, "#1E40AF", "Exists", "Han3.4")

    # Populate Row 2: 2-Idem Strong (ALL 2/2 NC)
    for idx, v in enumerate(orders):
        if v in (4, 5, 6):
            why = "Han3.2" if v <= 5 else "M=1"
            draw_tile(idx, 2, ST_IMPOS, "#94A3B8", "#334155", "Impos.", why)
        elif v in (7, 8):
            draw_tile(idx, 2, ST_OPEN, ST_OPEN_BD, "#991B1B", "OPEN", "strong")
        elif v == 9:
            draw_tile(idx, 2, ST_COR, ST_COR_BD, "#115E59", "ZFT21", "+wit")
        elif v == 10:
            draw_tile(idx, 2, ST_BASE, ST_BASE_BD, "#92400E", "2/2 NC", "here*")
        elif v == 11:
            draw_tile(idx, 2, ST_NEW, "#1E3A8A", "#FFFFFF", "2/2 NC", "NEW")
        elif v in (12, 14, 15, 18, 19, 23):
            draw_tile(idx, 2, ST_COR, ST_COR_BD, "#115E59", "Han+", "wit")
        elif v == 20:
            draw_tile(idx, 2, ST_COR, ST_COR_BD, "#115E59", "Han+", "ThmA")
        else:
            draw_tile(idx, 2, ST_COR, ST_COR_BD, "#115E59", "Han+", "v>=12")

    # Legend bar at bottom of Panel B
    leg_y = gy0 + 3 * (cell_h + cgy) + 18
    legend_items = [
        (ST_NEW, "#1E3A8A", "New headline (no prior record located)"),
        (ST_BASE, ST_BASE_BD, "First published here* (earlier unpub. work)"),
        (ST_COR, ST_COR_BD, "Unified Thm (ZFT21 / Han Lem 2.4(3)+C2.6) + wit"),
        (ST_PRIOR, ST_PRIOR_BD, "Prior literature (Han25, BS26, ORSI#2528/HL)"),
        (ST_OPEN, ST_OPEN_BD, "Open (as of 2026-12-30)"),
        (ST_IMPOS, "#94A3B8", "Impossible"),
    ]
    # Two rows of 3 legend items for clean spacing
    col_xs = [bx + 24, bx + 485, bx + 1015]
    for idx, (fill, bd, label) in enumerate(legend_items):
        row = idx // 3
        col = idx % 3
        lx_i = col_xs[col]
        ly_i = leg_y + row * 28
        svg.append(
            f'<rect x="{lx_i}" y="{ly_i}" width="18" height="14" rx="3" fill="{fill}" stroke="{bd}" stroke-width="1.5"/>'
        )
        svg.append(
            f'<text x="{lx_i + 26}" y="{ly_i + 12}" class="legend-txt">{label}</text>'
        )

    svg.append(
        f'<text x="{bx + 24}" y="{by + bh - 12}" style="font-size:11px;fill:#64748B;">* First public release with full exact verification receipts (zero prior DOI). Abbreviations: Han25 = Han et al. (2025), BS26 = Ball &amp; Simoens (2026), ORSI = OpenRSI #2528, HL = Hernandez Lopez (2026), ZFT21 = Zang et al. (2021).</text>'
    )

    svg.append("</svg>")
    return "\n".join(svg)


def render_png(svg_text, out_path):
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="moqls_fig_") as td:
        svg_path = Path(td) / "moqls_landscape.svg"
        svg_path.write_text(svg_text, encoding="utf-8")

        # Prefer headless Chrome for pixel-exact SVG typography, fall back to ImageMagick
        chrome = Path("/Applications/Google Chrome.app/Contents/MacOS/Google Chrome")
        magick = shutil.which("magick")
        if chrome.is_file():
            html_path = Path(td) / "render.html"
            html_path.write_text(
                "<!DOCTYPE html><html><body style='margin:0;padding:0;background:#fff;'>"
                + svg_text
                + "</body></html>",
                encoding="utf-8",
            )
            res = subprocess.run(
                [
                    str(chrome),
                    "--headless=new",
                    "--disable-gpu",
                    "--hide-scrollbars",
                    "--force-device-scale-factor=2",
                    "--window-size=1600,960",
                    f"--screenshot={out_path}",
                    f"file://{html_path}",
                ],
                capture_output=True,
                text=True,
            )
            if res.returncode == 0 and out_path.is_file():
                print(f"RENDERED {out_path} via headless Chrome (3200x1920 @2x)")
                return
        if magick:
            res = subprocess.run(
                [magick, "-density", "192", str(svg_path), "-background", "white", "-flatten", str(out_path)],
                capture_output=True,
                text=True,
            )
            if res.returncode == 0 and out_path.is_file():
                print(f"RENDERED {out_path} via ImageMagick")
                return
        raise RuntimeError("No SVG renderer available (need Google Chrome or ImageMagick `magick`)")


def main():
    svg_text = build_svg()
    render_png(svg_text, OUT_PNG)


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        sys.exit(1)

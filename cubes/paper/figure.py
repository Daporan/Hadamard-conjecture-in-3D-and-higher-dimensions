"""Draw the transverse rectangles in the proof. Requires ReportLab."""

from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas

fonts = Path("/usr/share/fonts/truetype/liberation")
for weight in ("Regular", "Bold"):
    pdfmetrics.registerFont(TTFont("Body"+weight, str(fonts / ("LiberationSans-"+weight+".ttf"))))

c = canvas.Canvas("rectangles.pdf", pagesize=(446, 144), invariant=1, initialFontName="BodyRegular")
c.setTitle("Comparing the four transverse rectangles")
navy, green, rust = "#142D47", "#006958", "#984213"
gray = "#485B6E"


def label(x, y, s, size=9.4, bold=False, ink=navy):
    c.setFillColor(HexColor(ink))
    c.setFont("BodyBold" if bold else "BodyRegular", size)
    c.drawCentredString(x, y, s)


def panel(x, width, header, cells):
    label(x+width/2, 130, header, 10.1, True)
    for j in range(2):
        label(x+width*(j+0.5)/2, 111, "RS"[j], 9.5, True, gray)
        label(x-8, 83-42*j, "RS"[j], 9.5, True, gray)
    for k, s in enumerate(cells):
        j, i = divmod(k, 2)
        left, bottom = x+i*width/2, 65-42*j
        ink, fill = ((green, "#DDF1EC") if k == 0 else
                     (rust, "#FAEADC") if k == 3 else (navy, "#E4ECF3"))
        c.setFillColor(HexColor(fill))
        c.rect(left+0.7, bottom+0.7, width/2-1.4, 40.6, fill=1, stroke=0)
        label(left+width/4, bottom+17.5, s, 9.5, True, ink)


panel(14, 105, "Fixed index in R", ("RRR", "RRS", "RSR", "RSS"))
panel(159, 105, "Fixed index in S", ("SRR", "SRS", "SSR", "SSS"))
panel(305, 139, "Why the sum vanishes", ("Bit offsets", "Shift", "Shift", "Binary tile"))
label(132, 59, "×", 15, False, gray)
label(276, 59, "→", 15, False, gray)
label(223, 5, "Rows and columns are the two free indices. The rectangles are schematic.", 9, False, gray)
c.showPage()
c.save()

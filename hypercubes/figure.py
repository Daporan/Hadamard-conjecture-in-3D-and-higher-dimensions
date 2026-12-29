"""Produce a vector diagram of the two first matchings in the proof."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor as colour
from hyperplanes import Hypercube
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
for face in ("Regular","Bold"):
    pdfmetrics.registerFont(TTFont("LS-"+face, "/usr/share/fonts/truetype/liberation/LiberationSans-"+face+".ttf"))

H = Hypercube(22)
W, K = 436, 163
c = canvas.Canvas("matchings.pdf", pagesize=(W, K), invariant=1, initialFontName="LS-Regular")
c.setTitle("Two consecutive matchings when n = 11")
navy = "#142D47"
green = "#006958"
amber = "#984213"
gray = "#485B6E"

def label(x,y,s,ink=navy,size=9,bold=False,center=False):
    c.setFillColor(colour(ink))
    c.setFont("LS-Bold" if bold else "LS-Regular",size)
    (c.drawCentredString if center else c.drawString)(x,y,s)

cell=12
for i in range(11):
    label(7,135-cell*i,str(i),gray,7.2,center=True)
    label(23+cell*i,148,str(i),gray,7.2,center=True)
    for j in range(11):
        g, size, z = H.locate(i,j)
        fill=[green,amber][g] if g<2 else "#E9EEF2"
        c.setFillColor(colour(fill))
        c.rect(17+cell*j,132-cell*i,11.3,11.3,stroke=0,fill=1)
        if g<2:
            label(22.7+cell*j,135.2-cell*i,str(z+9*g),"#FFFFFF",7.15,True,True)
label(173,138,"First two groups in an 11 by 11 grid",navy,12,True)
label(173,119,"Rows and columns are numbered from 0 to 10.",gray,9.3)
label(173,106,"The entries show positions along the walk.",gray,9.3)
for y,ink,h,t in [
 (80, green, "Group 0     /     nine positions", "Indices 0 to 8 lie on the main diagonal."),
 (39, amber, "Group 1     /     eight positions", "Indices 9 to 16 cross to the next diagonal.")]:
    c.setFillColor(colour(ink))
    c.rect(173,y,8,8,stroke=0,fill=1)
    label(188,y,h,ink,10,True)
    label(188,y-14,t,gray,9.3)
c.showPage()
c.save()

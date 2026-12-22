"""Typeset the mathematics and add running heads and PDF navigation.

Build with Python 3.12, pypdf 6.21.4, reportlab 4.4.9, and a TeX Live
installation containing the packages in guide.tex. No tutorial dependency.
"""
from io import BytesIO
from pathlib import Path
import subprocess
import tempfile

from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

PAGES = [
    ("The question", "Why selection has to come first", "run.py", "Introduction"),
    ("The two tables", "From a matrix to a scalar word", "projection.py", "Sections 3 and 5.1"),
    ("Exact support", "Which errors did the projection erase?", "projection.py", "Section 4.1"),
    ("Two anchors", "What two evaluations fix", "anchors.py", "Lemma 4.2"),
    ("Early readout", "Why the cubic coefficient survives", "early_read.py", "Theorem 4.4"),
    ("One switch", "The 4 / 2 / 2 transcript", "switch.py", "Section 5.1"),
    ("Recovery", "How the extractor returns to the matrix", "extract.py", "Section 5.3"),
    ("Hybrid", "What changes at full scale", "-m unittest -v", "Sections 6 and 7"),
]
BASE = Path(__file__).resolve().parent
NAVY, GRAY, HAIR = "#1B365D", "#505D69", "#C6CED6"


def furniture(width, height, page, topic, command, ref):
    """Draw the page frame as a vector layer."""
    buf = BytesIO()
    c = Canvas(buf, pagesize=(width, height), invariant=True)
    l, r = 54, width-54

    def label(x, y, string, color=GRAY, face="Helvetica", size=9, right=False):
        c.setFont(face, size)
        c.setFillColor(HexColor(color))
        (c.drawRightString if right else c.drawString)(x, y, string)

    label(l, height-41, "COLUMN SWITCH", NAVY, "Helvetica-Bold", 9)
    label(l+92, height-41, "/    " + topic.upper(), GRAY, "Helvetica", 9)
    label(r, height-41, f"{page:02}   /   08", NAVY, "Helvetica-Bold", 9, True)
    for i in range(8):
        c.setStrokeColor(HexColor(NAVY if page == i+1 else HAIR))
        c.setLineWidth(1.6)
        c.line(r-154+13*i, height-38, r-144+13*i, height-38)
    c.setStrokeColor(HexColor(HAIR))
    c.setLineWidth(0.55)
    c.line(l, 58, r, 58)
    label(l, 38, "RUN", NAVY, "Helvetica-Bold", 8.5)
    label(l+30, 37.6, "python " + command, NAVY, "Courier", 10)
    label(r, 38, "Hybrid Rev3    /    " + ref, right=True)
    c.showPage()
    c.save()
    return PdfReader(BytesIO(buf.getvalue())).pages[0]


def build():
    with tempfile.TemporaryDirectory() as tmp:
        args = ["pdflatex", "-halt-on-error", "-interaction=nonstopmode",
                "-no-shell-escape", "-output-directory=" + tmp, "guide.tex"]
        proc = subprocess.run(args, cwd=BASE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = proc.stdout.decode("utf-8", errors="replace")
        if proc.returncode:
            raise RuntimeError(output[-2000:])
        for line in output.splitlines():
            if "Warning" in line or "Overfull" in line or "Underfull" in line:
                print(line)
        src = PdfReader(Path(tmp) / "guide.pdf")
        if len(src.pages) != len(PAGES):
            raise ValueError(f"Expected 8 pages, got {len(src.pages)}")
        pdf = PdfWriter()
        pdf.add_metadata({"/Title": "Column Switch | One opening by hand",
                          "/Author": "Column Switch project",
                          "/Subject": "AI generated all original content. Humans only set the research direction."})
        for i, (topic, title, cmd, ref) in enumerate(PAGES, 1):
            p = src.pages[i-1]
            p.merge_page(furniture(float(p.mediabox.width), float(p.mediabox.height),
                                   i, topic, cmd, ref))
            pdf.add_page(p)
            pdf.add_outline_item(f"{i}. {title}", i-1)
        dest = BASE.parent / "Column_Switch_Illustrated.pdf"
        pdf.write(dest)
        print("Built", dest.name)


if __name__ == "__main__":
    build()

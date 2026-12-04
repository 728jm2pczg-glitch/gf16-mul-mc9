# Typesetting the manuscripts

`paper_en.md` and `paper_ja.md` are the editable source texts. Display and inline mathematics use TeX notation. `render.mjs` uses Node.js, Marked and KaTeX to create a self-contained HTML print input. `paper.css` controls A4 layout. No fetches are performed by the rendering script.

With a recent Node.js supporting `import.meta.resolve`, an existing installation of Marked and KaTeX, and their modules available to Node, run the following in this directory.

```sh
node render.mjs paper_en.md paper_en.html
node render.mjs paper_ja.md paper_ja.html
```

The render used Marked 17.0.5 and KaTeX 0.16.47. For installations outside the normal module search path, `MARKED_MODULE` and `KATEX_MODULE` can point to the JavaScript module entry files, and `KATEX_DIST` to the directory containing `katex.min.css` and the `fonts` directory. The supplied print run used the distributed KaTeX 0.16.21 stylesheet and WOFF2 resources.

Open the generated HTML in a Chromium browser and print to PDF with A4 paper, a scale of 100% and the browser's additional headers and footers disabled. The stylesheet supplies running titles and page numbers. The published layout uses Georgia for English, Hiragino Mincho ProN for Japanese and Menlo for code. The stylesheet includes fallback fonts. Pagination and PDF metadata may differ with the browser, platform and installed fonts.

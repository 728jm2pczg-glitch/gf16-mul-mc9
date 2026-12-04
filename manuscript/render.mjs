import fs from 'node:fs';
import path from 'node:path';
import {pathToFileURL,fileURLToPath} from 'node:url';
// An absolute module override supports existing offline installations.
const modulePath = (name, override) => override ? pathToFileURL(path.resolve(override)).href : name;
const {marked}=await import(modulePath('marked', process.env.MARKED_MODULE));
const math=await import(modulePath('katex', process.env.KATEX_MODULE));
const renderToString=math.renderToString ?? math.default.renderToString;
const [input,output]=process.argv.slice(2);
const raw=fs.readFileSync(input,'utf8');
const m=/^---\n([\s\S]+?)\n---\n([\s\S]*)$/.exec(raw);
if(!m) throw Error('front matter');
const meta={};
for(const line of m[1].split('\n')){
 const[,key,value]=/^(\w+):\s*(.+)$/.exec(line)||[];
 if(key)meta[key]=value.replace(/^(['"])([\s\S]*)\1$/,'$2');
}
const esc=s=>s.replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/"/g,'&quot;');
const maths=[];
const body=m[2].replace(/^\x60{3}[^\n]*\n[\s\S]*?^\x60{3}[ \t]*$|^~{3}[^\n]*\n[\s\S]*?^~{3}[ \t]*$|\x60[^\x60\n]+\x60|\$\$([\s\S]+?)\$\$|\$([^$\n]+?)\$/gm,(entry,display,inline)=>{
 if(entry.startsWith('\x60') || entry.startsWith('~~~')) return entry;
 const id=maths.length;
 maths.push(renderToString(display??inline,{displayMode:display!==undefined,throwOnError:true,strict:'ignore',trust:false,output:'htmlAndMathml'}));
 return 'MATHPLACEHOLDER'+id+'END';
});
const html=marked.parse(body).replace(/MATHPLACEHOLDER(\d+)END/g,(_,id)=>maths[+id]);
const kit=process.env.KATEX_DIST || path.dirname(fileURLToPath(import.meta.resolve('katex')));
const styles=fs.readFileSync(path.join(kit,'katex.min.css'),'utf8').replace(/src:url\((fonts\/[^)]+\.woff2)\)[^}]+/g,(_,font)=>'src:url(data:font/woff2;base64,'+fs.readFileSync(path.join(kit,font)).toString('base64')+') format("woff2")');
meta.lang ??= path.basename(input).includes('ja') ? 'ja' : 'en';
const ja=meta.lang.startsWith('ja');
const style=fs.readFileSync(new URL('paper.css',import.meta.url),'utf8').replaceAll('LANGFONT',ja?'"Hiragino Mincho ProN","YuMincho",serif':'Georgia,"Times New Roman",serif').replace('RUNNING',ja?'GF(16) 乗算の非制限ブール乗法複雑性':'Multiplicative complexity of multiplication in GF(16)').replace('BODYSIZE',ja?'10.1pt':'10.8pt').replace('LEADING',ja?'1.68':'1.46');
const titleHTML=ja ? esc(meta.title).replace('における','における<br>') : esc(meta.title);
const refBlock=html.replace(/(<h1>(?:References|参考文献)<\/h1>[\s\S]*)$/, '<section class="references">$1</section>');
const contents='<!doctype html><html lang="'+esc(meta.lang)+'"><head><meta charset="utf-8"><title>'+esc(meta.title)+' · 1.0.1</title><style>'+styles+'\n'+style+'</style></head><body><header><h1>'+titleHTML+'</h1><div class="sub">'+esc(meta.subtitle??'')+'</div><div class="date">'+esc(meta.date??'')+'</div></header><main>'+refBlock+'</main></body></html>';
fs.writeFileSync(output,contents);
console.log(input,meta.lang,maths.length+' formulas',Buffer.byteLength(contents)+' bytes');

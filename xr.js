(()=>{
'use strict';
const canvas=document.getElementById('scene');
const el=id=>document.getElementById(id);
const viewArea=el('viewArea'),video=el('cameraFeed'),backdrop=el('cameraBackdrop');
const screenWorld={x:-4.35,y:3.65,z:-6.775,w:3.70,h:2.08125};
const wallArt={x:screenWorld.x,y:screenWorld.y,z:-7.015,w:4.06,h:2.42};
const displayArt={x:screenWorld.x,y:screenWorld.y,z:-6.765,w:screenWorld.w,h:screenWorld.h};
const labArt=new Image();let artTexture=null,artProg=null,artBuffer=null,artP=null,artUV=null,artMVP=null,artSampler=null;
const roomVideoURL='https://www.youtube-nocookie.com/embed/2qr2TCOqOuw?rel=0';
let roomVideoOpen=false,roomVideoSaved=null;
let stereo=false,gyroEnabled=false,gyroWaiting=false,gyroToken=0,gyroTimer=null,gyroBase=null,lastPose=null,gyroFrame=0;
let mode='model',cameraStream=null,cameraRequest=0,arAnchor=[.5,.55],cam={x:0,y:1.65,z:5.4,yaw:0,pitch:-.03};
let state={h:8,o:3,reacted:false},yaw=-.15,pitch=.15,zoom=1,objects=[],drag=false,prev=null,xrSession=null;
const H=[.84,.92,.95],O=[.89,.29,.24],B=[.43,.62,.63],F=[.13,.24,.24];
function atom(x,y,z,r,c){objects.push({x,y,z,r,c});}
function connect(p,q){for(let i=1;i<9;i++){const t=i/9;atom(p[0]+(q[0]-p[0])*t,p[1]+(q[1]-p[1])*t,p[2]+(q[2]-p[2])*t,.087,B)}}
function molecule(type,x,y,z){const a=(dx,dy,dz,r,c)=>atom(x+dx,y+dy,z+dz,r,c);if(type==='h'){connect([x-.15,y,z],[x+.15,y,z]);a(-.15,0,0,.154,H);a(.15,0,0,.154,H)}else if(type==='o'){connect([x-.19,y,z],[x+.19,y,z]);a(-.19,0,0,.215,O);a(.19,0,0,.215,O)}else{const p=[x,y+.06,z],q=[x-.24,y-.13,z],r=[x+.24,y-.13,z];connect(p,q);connect(p,r);a(0,.06,0,.225,O);a(-.24,-.13,0,.147,H);a(.24,-.13,0,.147,H)}}
function build(){objects=[];let arr=[];if(state.reacted){for(let i=0;i<state.r.prod;i++)arr.push('w');for(let i=0;i<state.r.h;i++)arr.push('h');for(let i=0;i<state.r.o;i++)arr.push('o')}else{for(let i=0;i<state.h;i++)arr.push('h');for(let i=0;i<state.o;i++)arr.push('o')}
const cols=arr.length>10?6:arr.length>5?5:Math.max(arr.length,1),rows=Math.ceil(arr.length/cols),spacing=.94;arr.forEach((t,i)=>{const row=Math.floor(i/cols),n=Math.min(cols,arr.length-row*cols),col=i%cols;const x=(col-(n-1)/2)*spacing,y=((rows-1)/2-row)*.95;molecule(t,x,y,0)});}
function id(){return [1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1]}
function mul(a,b){const r=Array(16).fill(0);for(let c=0;c<4;c++)for(let row=0;row<4;row++)for(let k=0;k<4;k++)r[c*4+row]+=a[k*4+row]*b[c*4+k];return r}
function tr(x,y,z){let m=id();m[12]=x;m[13]=y;m[14]=z;return m}
function stretch(x,y,z){let m=id();m[0]=x;m[5]=y;m[10]=z;return m}
function sc(s){let m=id();m[0]=m[5]=m[10]=s;return m}
function ry(t){let m=id(),c=Math.cos(t),s=Math.sin(t);m[0]=c;m[2]=-s;m[8]=s;m[10]=c;return m}
function rx(t){let m=id(),c=Math.cos(t),s=Math.sin(t);m[5]=c;m[6]=s;m[9]=-s;m[10]=c;return m}
function persp(f,a,n,fair){const t=1/Math.tan(f/2);return[t/a,0,0,0,0,t,0,0,0,0,(fair+n)/(n-fair),-1,0,0,2*fair*n/(n-fair),0]}
function sphere(){const v=[];const point=(lat,lon)=>[Math.sin(lat)*Math.cos(lon),Math.cos(lat),Math.sin(lat)*Math.sin(lon)];for(let i=0;i<14;i++)for(let j=0;j<20;j++){let a=point(i*Math.PI/14,j*2*Math.PI/20),b=point((i+1)*Math.PI/14,j*2*Math.PI/20),c=point((i+1)*Math.PI/14,(j+1)*2*Math.PI/20),d=point(i*Math.PI/14,(j+1)*2*Math.PI/20);v.push(...a,...b,...c,...a,...c,...d)}return new Float32Array(v)}
let gl=canvas.getContext('webgl',{alpha:true,antialias:true,xrCompatible:true}),prog,buf,count,uMVP,uNormal,uColor,pos,ctx;
function shader(kind,src){let x=gl.createShader(kind);gl.shaderSource(x,src);gl.compileShader(x);if(!gl.getShaderParameter(x,gl.COMPILE_STATUS))throw new Error(gl.getShaderInfoLog(x));return x}
if(gl){try{prog=gl.createProgram();gl.attachShader(prog,shader(gl.VERTEX_SHADER,'attribute vec3 a; uniform mat4 mvp; uniform mat4 normalM; varying vec3 v; void main(){gl_Position=mvp*vec4(a,1.0);v=normalize((normalM*vec4(a,0.0)).xyz);}'));gl.attachShader(prog,shader(gl.FRAGMENT_SHADER,'precision mediump float; uniform vec3 color; varying vec3 v; void main(){vec3 n=normalize(v);float d=max(dot(n,normalize(vec3(-0.5,0.9,0.8))),0.0);float spec=pow(max(dot(n,normalize(vec3(-0.2,0.5,1.0))),0.0),22.0);gl_FragColor=vec4(color*(0.31+0.76*d)+0.3*spec,1.0);}'));gl.linkProgram(prog);if(!gl.getProgramParameter(prog,gl.LINK_STATUS))throw new Error(gl.getProgramInfoLog(prog));buf=gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,buf);const verts=sphere();count=verts.length/3;gl.bufferData(gl.ARRAY_BUFFER,verts,gl.STATIC_DRAW);pos=gl.getAttribLocation(prog,'a');uMVP=gl.getUniformLocation(prog,'mvp');uNormal=gl.getUniformLocation(prog,'normalM');uColor=gl.getUniformLocation(prog,'color');gl.enable(gl.DEPTH_TEST)}catch(e){console.warn(e);gl=null}}
if(!gl){let replacement=canvas;if(canvas.getContext('2d')===null){replacement=document.createElement('canvas');replacement.id=canvas.id;replacement.setAttribute('aria-label',canvas.getAttribute('aria-label'));canvas.replaceWith(replacement)}ctx=replacement.getContext('2d');}
let activeCanvas=ctx?ctx.canvas:canvas;activeCanvas.tabIndex=0;
// Flat-shaded geometry makes a real navigable 3D room, separate from molecule instances.
let roomProg,roomBuf,roomCount=0,rPos,rNormal,rMVP,rColor;
const room=[];
function box(x,y,z,w,h,d,c){room.push({x,y,z,w,h,d,c})}
function initRoom(){
 const wall=[.79,.90,.84],dark=[.17,.32,.27],trim=[.32,.61,.49],top=[.88,.92,.86],body=[.35,.54,.46];
 box(0,-.06,-1,14,.12,17,[.68,.77,.70]);box(0,2.65,-7.15,14,5.4,.2,wall);
 box(-7,2.65,-.3,.2,5.4,14,[.73,.84,.78]);box(7,2.65,-.3,.2,5.4,14,[.73,.84,.78]);
 box(0,5.4,-.3,14,.15,14,[.78,.85,.80]);box(0,2.65,6.7,14,5.4,.22,[.78,.87,.80]);box(0,.2,-7,14,.35,.12,dark);
 for(let i=-6;i<=6;i+=2)box(i,.006,-1,.018,.02,12,[.33,.46,.39]);
 for(let i=-6;i<=4;i+=2)box(0,.006,i,14,.02,.018,[.33,.46,.39]);
 // Panoramic green laboratory feature wall, alcoves, and illuminated shelves.
 // Left-hand teaching station: art panel behind a 16:9 monitor.
 box(wallArt.x,wallArt.y,-7.07,wallArt.w+.11,wallArt.h+.11,.09,[.78,.87,.80]);
 box(screenWorld.x,screenWorld.y,-6.94,screenWorld.w+.14,screenWorld.h+.14,.22,[.19,.36,.31]);
 box(screenWorld.x,screenWorld.y,-6.80,screenWorld.w,screenWorld.h,.05,[.065,.135,.15]);
 // Keep the centre clear for the molecular experiment, with a slim feature board.
 box(0,3.65,-6.99,3.40,1.45,.14,dark);
 box(0,3.65,-6.90,3.20,1.25,.06,[.13,.32,.28]);
 for(let i=0;i<3;i++)box(0,4.06-i*.39,-6.84,2.55-i*.20,.035,.06,[.71,.88,.59]);
 for(const x of [4.9]){box(x,2.5,-6.8,2.7,3.5,.45,body);box(x,1.1,-6.52,2.4,.12,.45,top);box(x,2.25,-6.52,2.4,.12,.45,top);box(x,3.4,-6.52,2.4,.12,.45,top);for(let i=0;i<3;i++){box(x-.75+i*.7,1.43,-6.48,.33,.53,.33,[.42+i*.12,.63,.55]);box(x-.75+i*.7,2.57,-6.48,.28,.42,.29,[.67,.77,.60]);}}
 // Central experiment table and side work benches.
 box(0,.88,0,4.2,.19,2.1,top);box(0,.98,0,4.02,.035,1.92,[.15,.38,.30]);
 for(const x of [-1.8,1.8])for(const z of [-.8,.8])box(x,.43,z,.19,.86,.18,dark);
 box(0,.4,0,3.5,.1,.3,trim);
 for(const x of [-4.7,4.7]){box(x,.95,-2.2,2.9,.18,2.4,top);box(x,.45,-2.2,2.65,.9,2.15,body);box(x,1.25,-3.02,1.05,.57,.25,[.12,.24,.23]);box(x,1.26,-2.87,.78,.35,.035,[.3,.65,.51]);box(x+.82,1.15,-1.9,.39,.35,.39,[.76,.90,.64]);}
 for(const x of [-4,0,4])box(x,5.29,-1,2.65,.06,.44,[.91,1,.88]);
 box(0,1.65,6.52,2,3.2,.12,dark);box(0,2.96,6.43,1.8,.35,.08,[.68,.87,.53]);box(-.7,1.45,6.43,.08,.42,.1,[.84,.89,.76]);
 if(!gl)return;
 const verts=[];const faces=[
 [[1,0,0],[[.5,-.5,-.5],[.5,.5,-.5],[.5,.5,.5],[.5,-.5,.5]]],
 [[-1,0,0],[[-.5,-.5,.5],[-.5,.5,.5],[-.5,.5,-.5],[-.5,-.5,-.5]]],
 [[0,1,0],[[-.5,.5,-.5],[-.5,.5,.5],[.5,.5,.5],[.5,.5,-.5]]],
 [[0,-1,0],[[-.5,-.5,.5],[-.5,-.5,-.5],[.5,-.5,-.5],[.5,-.5,.5]]],
 [[0,0,1],[[-.5,-.5,.5],[.5,-.5,.5],[.5,.5,.5],[-.5,.5,.5]]],
 [[0,0,-1],[[.5,-.5,-.5],[-.5,-.5,-.5],[-.5,.5,-.5],[.5,.5,-.5]]]];
 for(const [n,vs] of faces)for(const i of [0,1,2,0,2,3])verts.push(...vs[i],...n);
 try{roomProg=gl.createProgram();gl.attachShader(roomProg,shader(gl.VERTEX_SHADER,'attribute vec3 a;attribute vec3 norm;uniform mat4 mvp;varying float light;void main(){gl_Position=mvp*vec4(a,1.0);light=.58+.42*max(dot(norm,normalize(vec3(-.25,.8,.65))),0.0);}'));gl.attachShader(roomProg,shader(gl.FRAGMENT_SHADER,'precision mediump float;uniform vec3 color;varying float light;void main(){gl_FragColor=vec4(color*light,1.0);}'));gl.linkProgram(roomProg);if(!gl.getProgramParameter(roomProg,gl.LINK_STATUS))throw new Error('room shader');roomBuf=gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,roomBuf);gl.bufferData(gl.ARRAY_BUFFER,new Float32Array(verts),gl.STATIC_DRAW);roomCount=verts.length/6;rPos=gl.getAttribLocation(roomProg,'a');rNormal=gl.getAttribLocation(roomProg,'norm');rMVP=gl.getUniformLocation(roomProg,'mvp');rColor=gl.getUniformLocation(roomProg,'color')}catch(e){roomProg=null;console.warn(e)}
}
function renderRoom(vp){if(!roomProg)return;gl.useProgram(roomProg);gl.bindBuffer(gl.ARRAY_BUFFER,roomBuf);gl.enableVertexAttribArray(rPos);gl.enableVertexAttribArray(rNormal);gl.vertexAttribPointer(rPos,3,gl.FLOAT,false,24,0);gl.vertexAttribPointer(rNormal,3,gl.FLOAT,false,24,12);for(const q of room){const m=mul(tr(q.x,q.y,q.z),stretch(q.w,q.h,q.d));gl.uniformMatrix4fv(rMVP,false,new Float32Array(mul(vp,m)));gl.uniform3fv(rColor,new Float32Array(q.c));gl.drawArrays(gl.TRIANGLES,0,roomCount)}gl.disableVertexAttribArray(rNormal);gl.disableVertexAttribArray(rPos)}
initRoom();
function setupRoomArt(){
 if(!gl||!labArt.complete||!labArt.naturalWidth)return;
 try{
  artProg=gl.createProgram();
  gl.attachShader(artProg,shader(gl.VERTEX_SHADER,'attribute vec3 p;attribute vec2 uv;uniform mat4 mvp;varying vec2 tex;void main(){gl_Position=mvp*vec4(p,1.);tex=uv;}'));
  gl.attachShader(artProg,shader(gl.FRAGMENT_SHADER,'precision mediump float;varying vec2 tex;uniform sampler2D poster;void main(){gl_FragColor=texture2D(poster,tex);}'));
  gl.linkProgram(artProg);if(!gl.getProgramParameter(artProg,gl.LINK_STATUS))throw Error('poster shader');
  artP=gl.getAttribLocation(artProg,'p');artUV=gl.getAttribLocation(artProg,'uv');artMVP=gl.getUniformLocation(artProg,'mvp');artSampler=gl.getUniformLocation(artProg,'poster');
  artBuffer=gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,artBuffer);
  gl.bufferData(gl.ARRAY_BUFFER,new Float32Array([-.5,-.5,0,0,0,.5,-.5,0,1,0,.5,.5,0,1,1,-.5,-.5,0,0,0,.5,.5,0,1,1,-.5,.5,0,0,1]),gl.STATIC_DRAW);
  artTexture=gl.createTexture();gl.activeTexture(gl.TEXTURE0);gl.bindTexture(gl.TEXTURE_2D,artTexture);
  gl.pixelStorei(gl.UNPACK_FLIP_Y_WEBGL,true);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,gl.RGBA,gl.UNSIGNED_BYTE,labArt);gl.pixelStorei(gl.UNPACK_FLIP_Y_WEBGL,false);
  gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.LINEAR);
 }catch(e){artTexture=null;console.warn('Latar monitor tidak dapat dimuat',e)}
}
function renderRoomArt(vp){
 if(!artTexture||!artProg)return;
 gl.useProgram(artProg);gl.bindBuffer(gl.ARRAY_BUFFER,artBuffer);gl.enableVertexAttribArray(artP);gl.enableVertexAttribArray(artUV);
 gl.vertexAttribPointer(artP,3,gl.FLOAT,false,20,0);gl.vertexAttribPointer(artUV,2,gl.FLOAT,false,20,12);
 gl.activeTexture(gl.TEXTURE0);gl.bindTexture(gl.TEXTURE_2D,artTexture);gl.uniform1i(artSampler,0);
 for(const q of [wallArt,displayArt]){const model=mul(tr(q.x,q.y,q.z),stretch(q.w,q.h,1));gl.uniformMatrix4fv(artMVP,false,new Float32Array(mul(vp,model)));gl.drawArrays(gl.TRIANGLES,0,6)}
 gl.disableVertexAttribArray(artP);gl.disableVertexAttribArray(artUV);
}
if(gl&&!roomProg){gl=null;const old=activeCanvas;const replacement=document.createElement('canvas');replacement.id=old.id;replacement.tabIndex=0;replacement.setAttribute('aria-label',old.getAttribute('aria-label'));old.replaceWith(replacement);ctx=replacement.getContext('2d');activeCanvas=replacement}
function renderGL(viewProj,world){gl.useProgram(prog);gl.bindBuffer(gl.ARRAY_BUFFER,buf);gl.enableVertexAttribArray(pos);gl.vertexAttribPointer(pos,3,gl.FLOAT,false,0,0);for(const q of objects){let worldModel=mul(world,mul(tr(q.x,q.y,q.z),sc(q.r)));gl.uniformMatrix4fv(uMVP,false,new Float32Array(mul(viewProj,worldModel)));gl.uniformMatrix4fv(uNormal,false,new Float32Array(worldModel));gl.uniform3fv(uColor,new Float32Array(q.c));gl.drawArrays(gl.TRIANGLES,0,count)}}
function drawFallback(w,h){ctx.clearRect(0,0,w,h);const c=Math.cos(yaw),s=Math.sin(yaw),cp=Math.cos(pitch),sp=Math.sin(pitch),m=Math.min(w/7.1,h/4.5)*zoom;let out=objects.map(o=>{let x=o.x*c+o.z*s,z=-o.x*s+o.z*c,y=o.y*cp-z*sp;return {...o,x,y,z:o.y*sp+z*cp}}).sort((a,b)=>a.z-b.z);for(const q of out){let k=7/(7-q.z),x=w*(mode==='ar'?arAnchor[0]:.5)+q.x*m*k,y=h*(mode==='ar'?arAnchor[1]:.5)-q.y*m*k,r=q.r*m*k;const grad=ctx.createRadialGradient(x-r*.3,y-r*.35,1,x,y,r);const col=q.c.map(v=>Math.round(v*255));grad.addColorStop(0,'white');grad.addColorStop(.26,'rgb('+col.join(',')+')');grad.addColorStop(1,'rgb('+col.map(v=>Math.round(v*.4)).join(',')+')');ctx.fillStyle=grad;ctx.beginPath();ctx.arc(x,y,r,0,2*Math.PI);ctx.fill()}}
// CPU perspective renderer: the same room geometry remains navigable without WebGL.
function drawRoomCPU(w,h,viewCam=cam,eyeOffset=0){
 ctx.clearRect(0,0,w,h);ctx.fillStyle='#1b3731';ctx.fillRect(0,0,w,h);
 const focal=h/(2*Math.tan((Math.PI/3)/Math.max(.8,zoom)/2)),cy=Math.cos(viewCam.yaw),sy=Math.sin(viewCam.yaw),cp=Math.cos(viewCam.pitch),sp=Math.sin(viewCam.pitch),near=.12;
 function view(x,y,z){x-=viewCam.x;y-=viewCam.y;z-=viewCam.z;const a=cy*x-sy*z,b=sy*x+cy*z;return [a,cp*y+sp*b,-(-sp*y+cp*b)]}
 function screen(v){return [w/2+v[0]*focal/v[2]+eyeOffset*focal/4.5,h/2-v[1]*focal/v[2]]}
 function clip(poly){const out=[];for(let i=0;i<poly.length;i++){const a=poly[i],b=poly[(i+1)%poly.length],ia=a[2]>=near,ib=b[2]>=near;if(ia)out.push(a);if(ia!==ib){const t=(near-a[2])/(b[2]-a[2]);out.push([a[0]+(b[0]-a[0])*t,a[1]+(b[1]-a[1])*t,near])}}return out}
 const corners=[[-1,-1,-1],[1,-1,-1],[1,1,-1],[-1,1,-1],[-1,-1,1],[1,-1,1],[1,1,1],[-1,1,1]];
 const faces=[[[0,3,2,1],[0,0,-1],.68],[[4,5,6,7],[0,0,1],.90],[[0,4,7,3],[-1,0,0],.76],[[1,2,6,5],[1,0,0],.71],[[0,1,5,4],[0,-1,0],.55],[[3,7,6,2],[0,1,0],1.03]];
 let shell=[],floorLines=[],items=[];
 for(let i=0;i<room.length;i++){
 const q=room[i],v=corners.map(([x,y,z])=>view(q.x+x*q.w/2,q.y+y*q.h/2,q.z+z*q.d/2));
 for(const [inds,n,lum] of faces){const nx=q.x+n[0]*q.w/2,ny=q.y+n[1]*q.h/2,nz=q.z+n[2]*q.d/2;if((viewCam.x-nx)*n[0]+(viewCam.y-ny)*n[1]+(viewCam.z-nz)*n[2]<=0)continue;
 const poly=clip(inds.map(j=>v[j]));if(poly.length<3)continue;const d=poly.reduce((a,p)=>a+p[2],0)/poly.length,col=q.c.map(x=>Math.round(Math.min(1,x*lum)*255));const obj={d,poly:poly.map(screen),fill:'rgb('+col.join(',')+')'};if(i<=5)shell.push(obj);else if(i<=19)floorLines.push(obj);else items.push(obj)}
 }
 // Image plane subdivided into small perspective-projected patches for Canvas fallback.
 if(labArt.complete&&labArt.naturalWidth&&viewCam.z>displayArt.z){
  for(const q of [wallArt,displayArt]){
   const pts=[[q.x-q.w/2,q.y+q.h/2,q.z],[q.x+q.w/2,q.y+q.h/2,q.z],[q.x+q.w/2,q.y-q.h/2,q.z],[q.x-q.w/2,q.y-q.h/2,q.z]].map(v=>view(...v));
   if(pts.every(v=>v[2]>=near))items.push({d:pts.reduce((sum,v)=>sum+v[2],0)/4,texture:q});
  }
 }
 const c=Math.cos(yaw),s=Math.sin(yaw),p=Math.cos(pitch),t=Math.sin(pitch);
 for(const o of objects){const x=o.x*c+o.z*s,z=-o.x*s+o.z*c,y=o.y*p-z*t,Z=o.y*t+z*p;const v=view(x*.57,1.91+y*.57,Z*.57);if(v[2]<near)continue;const [sx,sy]=screen(v),r=o.r*.57*focal/v[2];if(r<.3)continue;items.push({d:v[2],sx,sy,r,atom:o})}
 function drawTextured(q){
  const iw=labArt.naturalWidth,ih=labArt.naturalHeight;
  const toScreen=(u,v)=>{let p=view(q.x+(u-.5)*q.w,q.y+(.5-v)*q.h,q.z);return screen(p)};
  function tri(src,dst){
   const [s0,s1,s2]=src,[d0,d1,d2]=dst;
   const x1=s1[0]-s0[0],y1=s1[1]-s0[1],x2=s2[0]-s0[0],y2=s2[1]-s0[1],det=x1*y2-x2*y1;
   if(Math.abs(det)<.001)return;
   const dx1=d1[0]-d0[0],dy1=d1[1]-d0[1],dx2=d2[0]-d0[0],dy2=d2[1]-d0[1];
   const a=(dx1*y2-dx2*y1)/det,b=(dy1*y2-dy2*y1)/det,c=(dx2*x1-dx1*x2)/det,d=(dy2*x1-dy1*x2)/det,e=d0[0]-a*s0[0]-c*s0[1],f=d0[1]-b*s0[0]-d*s0[1];
   ctx.save();ctx.beginPath();ctx.moveTo(...d0);ctx.lineTo(...d1);ctx.lineTo(...d2);ctx.closePath();ctx.clip();ctx.transform(a,b,c,d,e,f);ctx.drawImage(labArt,0,0);ctx.restore();
  }
  const steps=3;
  for(let i=0;i<steps;i++)for(let j=0;j<steps;j++){
   const u=i/steps,v=j/steps,U=(i+1)/steps,V=(j+1)/steps;
   const s0=[u*iw,v*ih],s1=[U*iw,v*ih],s2=[U*iw,V*ih],s3=[u*iw,V*ih];
   const d0=toScreen(u,v),d1=toScreen(U,v),d2=toScreen(U,V),d3=toScreen(u,V);
   tri([s0,s1,s2],[d0,d1,d2]);tri([s0,s2,s3],[d0,d2,d3]);
  }
 }
 function paint(x){if(x.texture){drawTextured(x.texture);return}if(x.poly){ctx.beginPath();x.poly.forEach(([a,b],i)=>i?ctx.lineTo(a,b):ctx.moveTo(a,b));ctx.closePath();ctx.fillStyle=x.fill;ctx.fill();return}const {sx,sy,r,atom}=x;const col=atom.c.map(v=>Math.round(v*255));const grad=ctx.createRadialGradient(sx-r*.3,sy-r*.35,Math.max(.01,r*.02),sx,sy,r);grad.addColorStop(0,'#fff');grad.addColorStop(.28,'rgb('+col.join(',')+')');grad.addColorStop(1,'rgb('+col.map(v=>Math.round(v*.44)).join(',')+')');ctx.fillStyle=grad;ctx.beginPath();ctx.arc(sx,sy,r,0,Math.PI*2);ctx.fill()}
 shell.sort((a,b)=>b.d-a.d).forEach(paint);floorLines.sort((a,b)=>b.d-a.d).forEach(paint);items.sort((a,b)=>b.d-a.d).forEach(paint);
}
function eyeCamera(offset){return {...cam,x:cam.x+Math.cos(cam.yaw)*offset,z:cam.z-Math.sin(cam.yaw)*offset}}
function renderVREye(w,h,xOffset,offset){
 const c=eyeCamera(offset);gl.viewport(xOffset,0,w,h);
 const camera=mul(rx(-c.pitch),mul(ry(-c.yaw),tr(-c.x,-c.y,-c.z)));
 const projection=persp((Math.PI/3)/Math.max(.8,zoom),w/h,.08,50);
 // Parallel eye cameras, shifted projection converging at 4.5 scene units.
 projection[8]=-projection[0]*offset/4.5;
 const vp=mul(projection,camera);
 renderRoom(vp);renderRoomArt(vp);renderGL(vp,mul(tr(0,1.91,0),mul(sc(.57),mul(rx(pitch),ry(yaw)))));
}
// Projection matches both room renderers. When playing, face the real 3D
// monitor squarely and position the cross-origin web player exactly over it.
function projectRoomPoint(x,y,z,w,h){
 const cy=Math.cos(cam.yaw),sy=Math.sin(cam.yaw),cp=Math.cos(cam.pitch),sp=Math.sin(cam.pitch);
 const a=cy*(x-cam.x)-sy*(z-cam.z),b=sy*(x-cam.x)+cy*(z-cam.z),v=cp*(y-cam.y)+sp*b,d=sp*(y-cam.y)-cp*b;
 if(d<.12)return null;
 const focal=h/(2*Math.tan((Math.PI/3)/Math.max(.8,zoom)/2));
 return {x:w/2+a*focal/d,y:h/2-v*focal/d,d};
}
function frameVideo(w,h){
 // Fit the monitor in the canvas; at portrait sizes keep its entire 16:9 surface visible.
 const focal=h/(2*Math.tan(Math.PI/6)),scale=Math.min(w*(w<510?.91:.73)/screenWorld.w,h*(w<510?.78:.70)/screenWorld.h);
 const d=Math.max(3.4,Math.min(11.8,focal/scale));
 cam={x:screenWorld.x,y:screenWorld.y,z:screenWorld.z+d,yaw:0,pitch:0};
 const want=scale*d;
 zoom=Math.max(.8,Math.min(1.55,(Math.PI/3)/(2*Math.atan(h/(2*want)))));
}
function syncRoomVideo(w,h){
 const hot=el('roomVideoHotspot'),panel=el('roomVideoPanel'),close=el('roomVideoClose');
 if(mode!=='vr'||stereo||xrSession){hot.hidden=true;panel.hidden=true;close.hidden=true;return;}
 const centre=projectRoomPoint(screenWorld.x,screenWorld.y,screenWorld.z,w,h);
 const left=projectRoomPoint(screenWorld.x-screenWorld.w/2,screenWorld.y,screenWorld.z,w,h);
 const right=projectRoomPoint(screenWorld.x+screenWorld.w/2,screenWorld.y,screenWorld.z,w,h);
 const top=projectRoomPoint(screenWorld.x,screenWorld.y+screenWorld.h/2,screenWorld.z,w,h);
 const bottom=projectRoomPoint(screenWorld.x,screenWorld.y-screenWorld.h/2,screenWorld.z,w,h);
 const monitorW=left&&right?Math.abs(right.x-left.x):0;
 const monitorH=top&&bottom?Math.abs(bottom.y-top.y):0;
 if(roomVideoOpen){
  hot.hidden=true;
  const tl=projectRoomPoint(screenWorld.x-screenWorld.w/2,screenWorld.y+screenWorld.h/2,screenWorld.z,w,h);
  const br=projectRoomPoint(screenWorld.x+screenWorld.w/2,screenWorld.y-screenWorld.h/2,screenWorld.z,w,h);
  if(!tl||!br){panel.hidden=true;return;}
  panel.style.left=tl.x+'px';panel.style.top=tl.y+'px';
  panel.style.width=(br.x-tl.x)+'px';panel.style.height=(br.y-tl.y)+'px';panel.hidden=false;close.hidden=false;
 }else{
  panel.hidden=true;close.hidden=true;
  const labelW=Math.min(150,monitorW*.86),labelH=Math.min(34,monitorH*.56);
  hot.hidden=!centre||labelW<45||labelH<13||centre.x<labelW/2||centre.x>w-labelW/2||centre.y<labelH/2||centre.y>h-labelH/2||cam.z<screenWorld.z;
  if(!hot.hidden){
   hot.style.left=centre.x+'px';hot.style.top=centre.y+'px';
   hot.style.width=labelW+'px';hot.style.height=labelH+'px';
   hot.style.fontSize=Math.max(6,Math.min(14,labelW/8.5,labelH*.45))+'px';
  }
 }
}
function closeRoomVideo(restore=true){
 if(!roomVideoOpen)return;
 roomVideoOpen=false;el('roomVideoFrame').src='about:blank';el('roomVideoPanel').hidden=true;el('roomVideoClose').hidden=true;
 viewArea.classList.remove('video-watching');el('roomVideoButton').textContent='▶ Layar video pembelajaran';
 if(restore&&roomVideoSaved){cam={...roomVideoSaved.cam};zoom=roomVideoSaved.zoom}
 roomVideoSaved=null;
 if(mode==='vr')status.textContent='VR Laptop/HP aktif. Jelajahi ruangan, pilih monitor video, atau gunakan giroskop/headset HP.';
 redraw();
}
async function openRoomVideo(){
 if(mode!=='vr'||xrSession)return;
 if(roomVideoOpen){closeRoomVideo();return}
 if(stereo){setStereo(false);if(document.fullscreenElement===viewArea)try{await document.exitFullscreen()}catch{}}
 if(mode!=='vr')return;
 if(gyroEnabled||gyroWaiting)stopGyro('Giroskop dinonaktifkan saat menonton. Aktifkan kembali setelah menutup video.');
 roomVideoSaved={cam:{...cam},zoom};roomVideoOpen=true;
 viewArea.classList.add('video-watching');el('roomVideoButton').textContent='Tutup video';
 el('roomVideoFrame').src=roomVideoURL;
 status.textContent='Layar video aktif. Putar materi melalui pemutar YouTube; tutup video untuk kembali ke eksplorasi 3D.';
 redraw();requestAnimationFrame(redraw);
 viewArea.scrollIntoView({block:'center',behavior:'smooth'});
}
function redraw(){
 if(xrSession)return;
 let rect=activeCanvas.getBoundingClientRect();if(rect.width<2||rect.height<2)return;
 if(roomVideoOpen)frameVideo(rect.width,rect.height);
 const motion=stereo||gyroEnabled;
 const d=Math.min(motion?1.25:2,devicePixelRatio||1,motion?1100/rect.width:2000/rect.width);
 const w=Math.max(2,Math.floor(rect.width*d)),h=Math.max(2,Math.floor(rect.height*d));
 if(activeCanvas.width!==w||activeCanvas.height!==h){activeCanvas.width=w;activeCanvas.height=h}
 if(gl){
  gl.bindFramebuffer(gl.FRAMEBUFFER,null);gl.viewport(0,0,w,h);gl.clearColor(0,0,0,mode==='vr'?.99:0);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
  if(mode==='vr'){
   if(stereo){const left=Math.floor(w/2);renderVREye(left,h,0,-.032);renderVREye(w-left,h,left,.032)}else renderVREye(w,h,0,0);
  }else{
   const dist=Math.max(5.8,7.2/(w/h))/zoom;
   const ax=mode==='ar'?(arAnchor[0]-.5)*2*dist*Math.tan(Math.PI/6)*w/h:0,ay=mode==='ar'?(0.5-arAnchor[1])*2*dist*Math.tan(Math.PI/6):0;
   const v=mul(persp(Math.PI/3,w/h,.1,50),tr(ax,ay,-dist));renderGL(v,mul(rx(pitch),ry(yaw)));
  }
 }else if(ctx){
  if(mode==='vr'){
   if(stereo){const left=Math.floor(w/2);ctx.clearRect(0,0,w,h);for(const [start,width,offset] of [[0,left,-.032],[left,w-left,.032]]){ctx.save();ctx.translate(start,0);ctx.beginPath();ctx.rect(0,0,width,h);ctx.clip();drawRoomCPU(width,h,eyeCamera(offset),offset);ctx.restore()}}
   else drawRoomCPU(w,h);
  }else drawFallback(w,h);
 }
 syncRoomVideo(rect.width,rect.height);
}
function resultText(){const result=state.reacted?'H₂O: '+state.r.prod+' · Sisa H₂: '+state.r.h+' · Sisa O₂: '+state.r.o:'H₂: '+state.h+' · O₂: '+state.o;el('modeResult').textContent=result;el('stereoResultLeft').textContent=result;el('stereoResultRight').textContent=result;}
function setState(s){state=s;build();resultText();redraw()}
let start=null,moved=false;
activeCanvas.addEventListener('pointerdown',e=>{if(roomVideoOpen)return;drag=true;prev=[e.clientX,e.clientY];start=prev;moved=false;activeCanvas.focus({preventScroll:true});activeCanvas.setPointerCapture(e.pointerId)});
activeCanvas.addEventListener('pointermove',e=>{if(!drag)return;const dx=e.clientX-prev[0],dy=e.clientY-prev[1];if(Math.hypot(e.clientX-start[0],e.clientY-start[1])>5)moved=true;if(mode==='vr'){const deltaYaw=-dx*.0045,deltaPitch=-dy*.0045;cam.yaw+=deltaYaw;cam.pitch=Math.max(-1.05,Math.min(1.05,cam.pitch+deltaPitch));if(gyroBase){gyroBase.camYaw+=deltaYaw;gyroBase.camPitch+=deltaPitch;}}else if(moved){yaw+=dx*.009;pitch=Math.max(-1.2,Math.min(1.2,pitch+dy*.009));}prev=[e.clientX,e.clientY];redraw()});
activeCanvas.addEventListener('pointerup',e=>{if(drag&&!moved&&mode==='ar'){const r=activeCanvas.getBoundingClientRect();arAnchor=[Math.max(.2,Math.min(.8,(e.clientX-r.left)/r.width)),Math.max(.25,Math.min(.75,(e.clientY-r.top)/r.height))];redraw()}else if(drag&&!moved&&stereo&&mode==='vr'&&document.fullscreenElement===viewArea){window.xrReact?.()}drag=false});
activeCanvas.addEventListener('pointercancel',()=>drag=false);
function move(fwd,side){if(mode!=='vr'||roomVideoOpen)return;const v=.34,dx=(-Math.sin(cam.yaw)*fwd+Math.cos(cam.yaw)*side)*v,dz=(-Math.cos(cam.yaw)*fwd-Math.sin(cam.yaw)*side)*v;let nx=Math.max(-5.9,Math.min(5.9,cam.x+dx)),nz=Math.max(-5.25,Math.min(5.1,cam.z+dz));if(Math.abs(nx)<2.4&&Math.abs(nz)<1.3){if(Math.abs(cam.x)>=2.4)nx=cam.x;else if(Math.abs(cam.z)>=1.3)nz=cam.z;else return;}cam.x=nx;cam.z=nz;redraw()}
function look(angle){if(roomVideoOpen)return;cam.yaw+=angle;if(gyroBase)gyroBase.camYaw+=angle;redraw()}
document.addEventListener('keydown',e=>{if(roomVideoOpen&&e.key==='Escape'){closeRoomVideo();return}if(roomVideoOpen||mode!=='vr'||el('lab').hidden||e.ctrlKey||e.metaKey||e.altKey||/INPUT|TEXTAREA|SELECT|BUTTON/.test(e.target.tagName))return;const k=e.key.toLowerCase();if(['w','a','s','d','arrowup','arrowdown','arrowleft','arrowright','q','e'].includes(k)){e.preventDefault();if(k==='w'||k==='arrowup')move(1,0);if(k==='s'||k==='arrowdown')move(-1,0);if(k==='a')move(0,-1);if(k==='d')move(0,1);if(k==='arrowleft'||k==='q')look(.12);if(k==='arrowright'||k==='e')look(-.12)}});
for(const [id,f,s] of [['walkForward',1,0],['walkBack',-1,0],['walkLeft',0,-1],['walkRight',0,1]])el(id).onclick=()=>{move(f,s);activeCanvas.focus({preventScroll:true})};
el('zoomIn').onclick=()=>{zoom=Math.min(1.55,zoom+.15);redraw()};el('zoomOut').onclick=()=>{zoom=Math.max(.55,zoom-.15);redraw()};
el('resetView').onclick=()=>{if(roomVideoOpen)closeRoomVideo(false);yaw=-.15;pitch=.15;zoom=1;arAnchor=[.5,.55];cam={x:0,y:1.65,z:5.4,yaw:0,pitch:-.03};if(gyroEnabled)calibrateGyro();redraw()};
new ResizeObserver(redraw).observe(activeCanvas);
function stopCamera(){cameraRequest++;if(cameraStream){cameraStream.getTracks().forEach(t=>t.stop());cameraStream=null}video.srcObject=null;video.hidden=true;backdrop.hidden=mode!=='ar';el('startCamera').hidden=false;el('startCamera').disabled=false;el('stopCamera').hidden=true;el('cameraState').textContent='Pratinjau AR tanpa kamera.';}
async function startCamera(){
 if(mode!=='ar'||cameraStream)return;
 const id=++cameraRequest;el('startCamera').disabled=true;el('cameraState').textContent='Meminta izin kamera…';
 if(!navigator.mediaDevices?.getUserMedia){el('cameraState').textContent='Browser tidak menyediakan akses kamera. Pratinjau tetap tersedia.';el('startCamera').disabled=false;return}
 try{
  const stream=await navigator.mediaDevices.getUserMedia({video:{width:{ideal:1280},height:{ideal:720},facingMode:{ideal:'environment'}},audio:false});
  if(id!==cameraRequest||mode!=='ar'){stream.getTracks().forEach(t=>t.stop());return}
  cameraStream=stream;const facing=stream.getVideoTracks()[0]?.getSettings?.().facingMode;video.classList.toggle('is-mirrored',facing==='user'||(!facing&&!matchMedia('(pointer: coarse)').matches));video.srcObject=stream;await video.play();if(id!==cameraRequest||mode!=='ar')return;
  video.hidden=false;backdrop.hidden=true;el('startCamera').hidden=true;el('stopCamera').hidden=false;el('cameraState').textContent='Kamera aktif · tap/klik untuk menempatkan model. Video tidak dikirim ke server.';
  stream.getVideoTracks().forEach(t=>t.addEventListener('ended',()=>{if(cameraStream===stream){stopCamera();el('cameraState').textContent='Kamera terputus. Pratinjau tetap tersedia.'}}));
 }catch(e){
  if(id!==cameraRequest)return;stopCamera();el('cameraState').textContent=e.name==='NotAllowedError'?'Izin kamera ditolak. Izinkan kamera pada ikon di bilah alamat, lalu coba lagi.':e.name==='NotFoundError'?'Kamera tidak ditemukan. Pratinjau tetap tersedia.':'Kamera tidak dapat digunakan. Periksa izin atau aplikasi lain yang memakai kamera.';
 }finally{if(id===cameraRequest)el('startCamera').disabled=false}
}
// Relative 3DoF head orientation. No sensor data is sent to a server.
const rad=Math.PI/180;
function wrapAngle(n){return Math.atan2(Math.sin(n),Math.cos(n))}
function sensorPose(alpha,beta,gamma){
 if(![alpha,beta,gamma].every(Number.isFinite))return null;
 // Device uses intrinsic Z, X', Y'' rotations. Forward is -device Z.
 const a=alpha*rad,b=beta*rad,g=gamma*rad;
 const x=-Math.sin(g),y=Math.sin(b)*Math.cos(g),z=-Math.cos(b)*Math.cos(g);
 const east=Math.cos(a)*x-Math.sin(a)*y,north=Math.sin(a)*x+Math.cos(a)*y;
 if(Math.hypot(east,north)<.20)return null; // nearly flat; yaw is indeterminate
 return {yaw:Math.atan2(-east,north),pitch:Math.asin(Math.max(-1,Math.min(1,z)))};
}
function updateGyroButton(){
 el('gyro').setAttribute('aria-pressed',String(gyroEnabled));
 el('gyro').textContent=gyroWaiting?'Menunggu sensor…':gyroEnabled?'Nonaktifkan giroskop':'Aktifkan giroskop';
 el('gyro').disabled=gyroWaiting&&!gyroEnabled;el('centerGyro').disabled=!gyroEnabled||gyroWaiting;
}
function stopGyro(message='Giroskop nonaktif. Seret layar atau gunakan navigasi untuk melihat sekeliling.'){
 gyroToken++;gyroEnabled=false;gyroWaiting=false;gyroBase=null;lastPose=null;clearTimeout(gyroTimer);
 window.removeEventListener('deviceorientation',handleDeviceOrientation);
 if(gyroFrame){cancelAnimationFrame(gyroFrame);gyroFrame=0}updateGyroButton();el('gyroState').textContent=message;
}
function calibrateGyro(){
 if(!gyroEnabled)return;
 // Face toward the experiment table; new heading is the zero for future rotation.
 cam.yaw=0;cam.pitch=-.03;gyroBase=null;
 if(lastPose)gyroBase={yaw:lastPose.yaw,pitch:lastPose.pitch,camYaw:cam.yaw,camPitch:cam.pitch};
 el('gyroState').textContent='Arah dikalibrasi. Gerakkan HP perlahan untuk melihat sekeliling.';redraw();
}
function handleDeviceOrientation(e){
 if(roomVideoOpen||!gyroEnabled||mode!=='vr')return;
 const p=sensorPose(e.alpha,e.beta,e.gamma);
 if(!p)return;
 lastPose=p;
 if(!gyroBase){
  gyroBase={yaw:p.yaw,pitch:p.pitch,camYaw:cam.yaw,camPitch:cam.pitch};gyroWaiting=false;clearTimeout(gyroTimer);updateGyroButton();
  el('gyroState').textContent='Giroskop aktif. Putar atau miringkan HP untuk melihat sekeliling; arah dapat dikalibrasi.';
 }
 const targetYaw=gyroBase.camYaw+wrapAngle(p.yaw-gyroBase.yaw),targetPitch=Math.max(-1.05,Math.min(1.05,gyroBase.camPitch+p.pitch-gyroBase.pitch));
 // Small smoothing filter to avoid sensor jitter and maintain short-path yaw wrap.
 cam.yaw+=wrapAngle(targetYaw-cam.yaw)*.45;cam.pitch+=(targetPitch-cam.pitch)*.45;
 if(!gyroFrame)gyroFrame=requestAnimationFrame(()=>{gyroFrame=0;redraw()});
}
async function toggleGyro(){
 if(mode!=='vr')return;if(roomVideoOpen)closeRoomVideo();
 if(gyroEnabled||gyroWaiting){stopGyro();redraw();return;}
 if(!window.isSecureContext||!window.DeviceOrientationEvent){stopGyro('Sensor orientasi tidak tersedia pada browser ini. Gunakan kontrol sentuh.');return;}
 const token=++gyroToken;gyroWaiting=true;updateGyroButton();
 el('gyroState').textContent='Meminta izin sensor orientasi…';
 try{
  if(typeof window.DeviceOrientationEvent.requestPermission==='function'){
   const result=await window.DeviceOrientationEvent.requestPermission();
   if(result!=='granted'){if(token===gyroToken)stopGyro('Izin sensor ditolak. Kontrol sentuh tetap tersedia.');return;}
  }
  if(token!==gyroToken||mode!=='vr')return;
  gyroEnabled=true;gyroBase=null;lastPose=null;updateGyroButton();
  el('gyroState').textContent='Pegang HP tegak menghadap depan dan gerakkan perlahan saat menunggu sensor.';
  window.addEventListener('deviceorientation',handleDeviceOrientation,{passive:true});
  gyroTimer=setTimeout(()=>{if(gyroWaiting){stopGyro('Data sensor tidak diterima. Coba HP/browser yang mendukung giroskop, atau gunakan kontrol sentuh.');redraw();}},4500);
 }catch(e){if(token===gyroToken)stopGyro('Izin sensor tidak dapat diberikan. Gunakan kontrol sentuh.')}
}
function setStereo(active){
 if(active&&roomVideoOpen)closeRoomVideo();
 stereo=active;viewArea.classList.toggle('mode-stereo',active);el('stereoOverlay').hidden=!active;
 el('headset').setAttribute('aria-pressed',String(active));el('headset').textContent=active?'Keluar headset':'Headset HP';el('exitStereo').hidden=!active;
 if(active){
  el('modeBadge').textContent='HEADSET HP · STEREO';
  el('modeGuide').textContent='Putar HP ke posisi horizontal · gunakan giroskop atau seret · duduk saat memakai headset';
  status.textContent='Mode stereoskopis aktif: tampilan kiri/kanan memiliki sudut pandang berbeda. Gunakan viewer HP yang kompatibel. Giroskop menyediakan rotasi 3DoF jika didukung, bukan pelacakan posisi kepala penuh. Tampilan tanpa koreksi lensa khusus. Gunakan sambil duduk.';
 }else if(mode==='vr'){
  el('modeBadge').textContent='LAB VIRTUAL · VR LAPTOP/HP';
  el('modeGuide').textContent='WASD / tombol arah untuk berjalan · seret layar untuk melihat sekeliling';
  status.textContent='VR Laptop/HP aktif. Gunakan kontrol arah, seret layar, atau aktifkan giroskop jika tersedia.';
 }
 redraw();requestAnimationFrame(redraw);
}
async function toggleStereo(){
 if(mode!=='vr')return;if(stereo){setStereo(false);if(document.fullscreenElement===viewArea)try{await document.exitFullscreen()}catch{};return;}
 setStereo(true);
 // Fullscreen is optional; phones without it still display the two eye viewports.
 try{if(viewArea.requestFullscreen&&!document.fullscreenElement)await viewArea.requestFullscreen()}catch{}
 if(!document.fullscreenElement)viewArea.scrollIntoView({block:'center',behavior:'smooth'});
}
function recenterOnRotate(){if(mode==='vr'&&gyroEnabled){gyroBase=null;lastPose=null;el('gyroState').textContent='Orientasi layar berubah. Pegang HP menghadap depan untuk kalibrasi ulang.';}redraw()}
window.screen.orientation?.addEventListener?.('change',recenterOnRotate);
el('gyro').onclick=toggleGyro;el('centerGyro').onclick=calibrateGyro;el('headset').onclick=toggleStereo;el('exitStereo').onclick=toggleStereo;
const status=document.getElementById('xrStatus');
function switchMode(next,askCamera=false){
 if(xrSession)return;if(mode===next){if(mode==='ar'&&askCamera&&!cameraStream)startCamera();return;}
 if(mode==='ar'&&next!=='ar')stopCamera();if(mode==='vr'&&next!=='vr'){if(roomVideoOpen)closeRoomVideo();stopGyro();if(stereo)setStereo(false)}mode=next;viewArea.classList.toggle('mode-vr',mode==='vr');viewArea.classList.toggle('mode-ar',mode==='ar');
 for(const [id,m] of [['normal','model'],['vr','vr'],['ar','ar']]){el(id).classList.toggle('active',mode===m);el(id).setAttribute('aria-pressed',String(mode===m))}
 el('modeOverlay').hidden=mode==='model';el('walkControls').hidden=mode!=='vr';el('cameraActions').hidden=mode!=='ar';el('vrActions').hidden=mode!=='vr';backdrop.hidden=mode!=='ar'||!!cameraStream;
 el('viewReact').hidden=mode==='model';el('toggleFull').hidden=mode==='model';
 if(mode==='vr'){el('modeBadge').textContent=stereo?'HEADSET HP · STEREO':'LAB VIRTUAL · VR LAPTOP/HP';el('modeGuide').textContent='WASD / tombol arah untuk berjalan · seret layar · pilih monitor video';status.textContent='VR Laptop/HP aktif. Jelajahi ruangan, pilih monitor video atau aktifkan giroskop dan headset HP.';activeCanvas.focus({preventScroll:true})}
 else if(mode==='ar'){el('modeBadge').textContent='AR KAMERA · PENEMPATAN MANUAL';el('modeGuide').textContent='Klik untuk menempatkan molekul · seret untuk memutar · +/− untuk ukuran';status.textContent='AR Kamera menumpangkan model pada kamera atau pratinjau meja. Posisi diatur dengan klik, bukan pelacakan permukaan fisik. Kamera hanya aktif setelah izin diberikan.';if(askCamera&&!cameraStream)startCamera()}
 else{status.textContent='Model 3D aktif. Pilih VR Laptop/HP atau AR Kamera untuk pengalaman lain.'}
 zoom=1;yaw=-.15;pitch=.15;arAnchor=[.5,.55];cam={x:0,y:1.65,z:5.4,yaw:0,pitch:-.03};resultText();redraw();requestAnimationFrame(redraw);
}
el('normal').onclick=()=>switchMode('model');el('vr').onclick=()=>switchMode('vr');el('ar').onclick=()=>switchMode('ar',true);
el('startCamera').onclick=startCamera;el('stopCamera').onclick=stopCamera;
el('viewReact').onclick=()=>{window.xrReact?.();activeCanvas.focus({preventScroll:true})};
el('toggleFull').onclick=async()=>{try{if(document.fullscreenElement)await document.exitFullscreen();else if(viewArea.requestFullscreen)await viewArea.requestFullscreen();else status.textContent='Layar penuh tidak didukung browser ini.'}catch{status.textContent='Layar penuh gagal dibuka; gunakan mode jendela.'}};
document.addEventListener('fullscreenchange',()=>{el('toggleFull').textContent=document.fullscreenElement?'Keluar layar penuh':'Layar penuh';redraw()});
el('roomVideoButton').onclick=openRoomVideo;el('roomVideoHotspot').onclick=openRoomVideo;el('roomVideoClose').onclick=()=>closeRoomVideo();
window.addEventListener('pagehide',()=>{if(roomVideoOpen)closeRoomVideo();stopCamera();stopGyro()});
window.Lab3D={setState,redraw,leave:()=>{if(mode!=='model')switchMode('model');if(document.fullscreenElement===viewArea)document.exitFullscreen().catch(()=>{})}};
async function openXR(mode){if(xrSession)return;if(!gl||!navigator.xr){status.textContent='Perangkat/browser ini belum mendukung WebXR. Gunakan mode 3D interaktif pada layar.';return}try{if(!await navigator.xr.isSessionSupported(mode)){status.textContent='Mode '+(mode==='immersive-ar'?'AR':'VR')+' belum didukung perangkat ini. Simulasi 3D tetap tersedia.';return}switchMode('model');const session=await navigator.xr.requestSession(mode,{optionalFeatures:['local-floor','dom-overlay'],domOverlay:{root:document.body}});xrSession=session;await gl.makeXRCompatible();const layer=new XRWebGLLayer(session,gl);session.updateRenderState({baseLayer:layer});let ref;let floor=false;try{if(mode==='immersive-vr'){ref=await session.requestReferenceSpace('local-floor');floor=true}else ref=await session.requestReferenceSpace('local')}catch{ref=await session.requestReferenceSpace('local')};status.textContent='XR aktif. Gunakan tombol select/ketuk untuk menjalankan atau mengulang reaksi. Keluar melalui kontrol perangkat.';session.addEventListener('select',()=>window.xrReact?.());session.addEventListener('end',()=>{xrSession=null;status.textContent='Sesi XR selesai. Mode 3D kembali aktif.';redraw()});function frame(t,f){if(!xrSession)return;session.requestAnimationFrame(frame);const pose=f.getViewerPose(ref);if(!pose)return;gl.bindFramebuffer(gl.FRAMEBUFFER,layer.framebuffer);gl.clearColor(.015,.06,.06,mode==='immersive-ar'?0:1);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);const world=mul(tr(0,floor?1.4:0,-1.85),sc(.34));for(const view of pose.views){const vp=layer.getViewport(view);gl.viewport(vp.x,vp.y,vp.width,vp.height);renderGL(mul(Array.from(view.projectionMatrix),Array.from(view.transform.inverse.matrix)),world)}}session.requestAnimationFrame(frame)}catch(e){if(xrSession){try{await xrSession.end()}catch{}xrSession=null;}status.textContent='Sesi XR tidak dapat dibuka. Periksa izin kamera/browser/perangkat, atau gunakan mode 3D.';redraw()}}
el('nativeVR').onclick=()=>openXR('immersive-vr');el('nativeAR').onclick=()=>openXR('immersive-ar');build();resultText();
labArt.onload=()=>{setupRoomArt();redraw()};labArt.onerror=()=>console.warn('Latar ilustrasi tidak dapat dimuat; monitor tetap berfungsi.');
labArt.src='latar_lab.jpg?v=2';redraw();
})();

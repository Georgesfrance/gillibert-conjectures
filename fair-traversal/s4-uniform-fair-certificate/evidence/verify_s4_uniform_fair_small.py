"""Independent exact replay: rebuild S4 and every edge/path; no search imports."""
import itertools,json,hashlib
from pathlib import Path
D=Path(__file__).parent
cert_path=D/'s4-uniform-fair-small-certificate.json'; C=json.loads(cert_path.read_text())
P=list(itertools.permutations(range(4))); index={g:i for i,g in enumerate(P)}
def mul(g,h):return tuple(g[h[i]] for i in range(4))
def inv(g):return tuple(g.index(i) for i in range(4))
def edge(a,b):return tuple(sorted((a,b)))
a=(1,0,2,3);b=(2,1,0,3);c=(3,1,2,0);d=(1,0,3,2)
ab=mul(a,b);gens=[a,b,c,d,ab,inv(ab)]
assert len(set(gens))==6 and all(inv(g) in gens for g in gens)
classes=[{edge(index[g],index[mul(g,s)]) for g in P} for s in gens[:4]]
classes += [{edge(index[g],index[mul(g,s)]) for g in P for s in gens[4:]}]
E=set.union(*classes); assert len(E)==72 and [len(x) for x in classes]==[12]*4+[24]
assert [sorted(e) for e in classes]==[[tuple(e) for e in cl] for cl in C['classes']]
assert all(sum(v in e for e in E)==6 for v in range(24))
trans=[[index[mul(h,g)] for g in P] for h in P]
assert len({tuple(t) for t in trans})==24
for t in trans:
 assert sorted(t)==list(range(24))
 assert {edge(t[u],t[v]) for u,v in E}==E
assert {t[0] for t in trans}==set(range(24))
coverage={e:0 for e in E}; count=0; actual_profiles=[]
for seed,coef,claimed in zip(C['seed_paths'],C['coefficients'],C['profiles'],strict=True):
 assert isinstance(coef,int) and coef>=0
 assert sorted(seed)==list(range(24))
 edges=[edge(u,v) for u,v in zip(seed,seed[1:])]
 assert len(edges)==23 and set(edges)<=E
 prof=[sum(e in cl for e in edges) for cl in classes];assert prof==claimed
 actual_profiles.append(prof)
 for t in trans:
  path=[t[v] for v in seed];assert sorted(path)==list(range(24))
  es=[edge(u,v) for u,v in zip(path,path[1:])];assert set(es)<=E
  for e in es:coverage[e]+=coef
  count+=coef
assert len(set(coverage.values()))==1
k=next(iter(coverage.values()));assert k>0 and count>0
assert count==C['number_of_paths'] and k==C['edge_coverage']
assert 23*count==72*k
from fractions import Fraction as Q
mat=[[Q(actual_profiles[i][j]-actual_profiles[0][j]) for j in range(4)] for i in range(1,5)]
det=Q(1)
for j in range(4):
 pivot=next(k for k in range(j,4) if mat[k][j])
 if pivot!=j:mat[j],mat[pivot]=mat[pivot],mat[j];det=-det
 v=mat[j][j];det*=v
 for row in range(j+1,4):
  ratio=mat[row][j]/v;mat[row]=[x-ratio*y for x,y in zip(mat[row],mat[j])]
assert det==1 and C['affine_profile_determinant']==det
assert all(n>0 for n in C['coefficients']) and C['uniform_profile_in_relative_interior']
out={'status':'PASS','vertices':24,'edges':72,'degree':6,'verified_transitive_group_order':24,
 'seed_count':len(C['seed_paths']),'profiles':actual_profiles,'coefficients':C['coefficients'],
 'number_of_paths':count,'each_edge_coverage':k,'lean_verified':False,
 'full_catalogue_resolution':False,'certificate_sha256':hashlib.sha256(cert_path.read_bytes()).hexdigest()}
(D/'s4-uniform-fair-small-independent-check.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
"""Expand finite witness proofs. Lean checks the generated module independently."""
mux=((0,2),(8,3),(1,5),(10,6),(11,7),(9,12),(13,4),(14,1),(0,13),(15,16))
guard=((0,1),(5,2),(6,3),(7,4),(5,8))
mw='111111 211111 231111 111111 111211 111111 111131 111111 111112 111111 211123 111113 211111 111113 211113 112111 211111 111113 223111 111113'.split()
gw='3111 1111 1211 1111 1131 1111 1112 1111 1123 1111'.split()
print('''import Base
namespace MC
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {V : Type} {G : Graph V}
''')
def make(name,pins,gates,words,cal,reads):
    ins=list('xy'[:len(cal)])
    k=len(ins)
    args=' '.join(ins)
    dim=k+pins
    params=f'({args} : V) (p : Fin {pins} → V)'
    def row(w):
        return '(fun i : Fin '+str(pins)+' => match i.val with '+''.join(f'| {i} => {int(x)-1} ' for i,x in enumerate(w[:-1]))+'| _ => '+str(int(w[-1])-1)+')'
    def vert(i):return ins[i] if i<k else f'(p {i-k})' if i<dim else f'({name}{i-dim} G {args} p)'
    for i,(a,b) in enumerate(gates):
        binders=params
        if name=='M' and i==0:binders=params.replace('x y','x _y')
        if name=='M' and i==2:binders=params.replace('x y','_x y')
        print(f'noncomputable def {name}{i} (G : Graph V) {binders} := J G {vert(a)} {vert(b)}')
    def gate(a,b):return f'Gate G {vert(a)} {vert(b)}'
    print(f'def {name}OK (G : Graph V) {params} : Prop :=\n  '+' ∧\n  '.join(gate(*ab) for ab in gates))
    def proof(i,w,inputs,res,indent):
        def col(j):return (inputs[j] if inputs[j]=='v' else f'({inputs[j]} : C)') if j<k else f'({int(w[j-k])-1} : C)' if j<dim else 'z'+str(j-dim)
        def rel(j,op,l):return f'{col(j)} {op} {col(l)}'
        names=[f'z{j}' for j in range(i)]
        types=[f'{names[j]} ≠ {col(a)} ∧ {names[j]} ≠ {col(b)}' for j,(a,b) in enumerate(gates[:i])]
        if i<len(gates):res=rel(gates[i][0],res,gates[i][1])
        else:res=res.replace('OUT',names[-1])
        vs=(['v'] if 'v' in inputs else [])+names
        typ=('∀ v : C, ' if 'v' in inputs else '')+''.join(f'∀ {z} : C, {a} → ' for z,a in zip(names,types))+res
        print(indent+'have check : '+typ+' := by decide +kernel')
        def fv(j):return f'(f {vert(j)})'
        actual=([fv(inputs.index('v'))] if 'v' in inputs else [])+[fv(dim+j) for j in range(i)]
        for j in range(i):
            print(indent+f'have e{j} : {fv(j+dim)} ≠ {fv(gates[j][0])} ∧ {fv(j+dim)} ≠ {fv(gates[j][1])} := g{j}.out hf')
        used=set(sum(gates[:i+1],()))
        rw=[f'h{a}' for a in ins if inputs[ins.index(a)]!='v' and ins.index(a) in used]+[f'hp {j}' for j in range(pins) if k+j in used]
        print(indent+'simp only ['+', '.join(rw)+'] at '+' '.join([f'e{j}' for j in range(i)]+['⊢']))
        print(indent+'all_goals exact check '+' '.join(([actual[0]] if 'v' in inputs else [])+[fv(dim+j)+' e'+str(j) for j in range(i)]))
    requirements=' ∧ '.join(f'f {x} = {v}' for x,v in zip(ins,cal))
    print(f'theorem {name}Legal {params}\n    (w : ∀ c : Fin {pins} → C, ∃ f, Proper G f ∧ {requirements} ∧ ∀ i, f (p i) = c i) :\n    {name}OK G {args} p := by')
    for i,ab in enumerate(gates):
        print(f'  have g{i} : {gate(*ab)} := by\n    apply legal')
        for u,op in enumerate(['=','≠']):
            word=words[2*i+u]
            print('    · obtain ⟨f,hf,'+','.join('h'+a for a in ins)+',hp⟩ := w '+row(word))
            print('      refine ⟨f,hf,?_⟩')
            proof(i,word,cal,op,'      ')
    gs=','.join(f'g{i}' for i in range(len(gates)))
    print('  exact ⟨'+gs+'⟩')
    for lemma,w,inputs,res in reads:
        req=' '.join(f'(h{x} : f {x} = {v})' for x,v in zip(ins,inputs) if v!='v')
        goal=res.replace('v','f '+ins[inputs.index('v')] if 'v' in inputs else 'v') .replace('OUT',f'f {vert(dim+len(gates)-1)}').replace('= v','= f '+ins[inputs.index('v')] if 'v' in inputs else '= v')
        print(f'theorem {lemma} {{'+args+f' : V}} {{p : Fin {pins} → V}} {{f : V → C}} (ok : {name}OK G {args} p) (hf : Proper G f) {req}\n    (hp : ∀ i, f (p i) = {row(w)} i) : {goal} := by')
        print('  obtain ⟨'+gs+'⟩ := ok')
        proof(len(gates),w,inputs,res,'  ')
make('H',4,guard,gw,'2',[
 ('idle','1111','v','OUT = 0'),('leftRail','2111','v','(v = 0 → OUT = 0) ∧ (OUT = 0 → v ≠ 2)'),
 ('rightRail','3111','v','(v = 0 → OUT = 0) ∧ (OUT = 0 → v ≠ 1)'),
 ('cal0','1331','2','OUT = 0'),('cal1','2332','2','OUT = 1')])
make('M',6,mux,mw,'01',[('goL','111213','v0','OUT = v'),('goR','221111','0v','OUT = v')])

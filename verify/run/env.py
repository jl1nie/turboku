import os,glob
R=os.path.dirname(os.path.abspath(__file__)); W=os.path.join(os.path.dirname(R),'.work')
def test(name): return max([p for p in glob.glob(f'{W}/ku/target/release/deps/{name}-*')+glob.glob(f'{W}/ku/target/release/build/ku/*/out/{name}-*') if not p.endswith('.d')],key=os.path.getmtime)
JUDGE=os.environ.get('JUDGE',f'{W}/nat/judge')

from math import isqrt
from pathlib import Path
from sys import argv

bound = int(argv[1])
top = bound*(bound-1)+1
prime = bytearray(b'\1')*(top+1)
prime[:2] = b'\0\0'
for p in range(2, isqrt(top)+1):
    if prime[p]:
        prime[p*p::p] = bytes((top-p*p)//p+1)

def edge(a,b):
    return prime[a*b+1]

def turns(path):
    yield 0
    if len(path)>1:
        yield len(path)
    for i in range(2,len(path)):
        if edge(path[0],path[i]):
            yield i

def flip(path,i):
    return path[:i][::-1] + path[i:] if i else path

def insert(path, vertex):
    if not path:
        return [vertex],0,0
    for i in turns(path):
        if edge(path[i-1] if i else path[0],vertex):
            return [vertex]+flip(path,i),i,0
    for i in turns(path):
        if not i:
            continue
        moved = flip(path,i)
        for j in turns(moved):
            if edge(moved[j-1] if j else moved[0],vertex):
                return [vertex]+flip(moved,j),i,j
    raise AssertionError((vertex, 'no rotation found'))

path=[]
actions=[]
for v in range(1,bound+1):
    path,i,j = insert(path,v)
    assert sorted(path)==list(range(1,v+1))
    assert all(edge(a,b) for a,b in zip(path,path[1:]))
    actions.append((i,j))
    if v%512==0:
        print(v,sum(x>0 for p in actions for x in p),flush=True)

width=(bound-1).bit_length()
packed=sum((i | (j<<width))<<(2*width*n) for n,(i,j) in enumerate(actions))
Path(f'tape-{bound}.txt').write_text(hex(packed)+'\n')
Path(f'path-{bound}.txt').write_text(' '.join(map(str,path))+'\n')

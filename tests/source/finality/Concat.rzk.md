Concatenate paths by induction on the second path.

~~~rzk
import Paths indPath [i] as ind
def concat [i] :
  Π (A:U i)(x:A)(y:A)(z:A)(p:[Id A x y])(q:[Id A y z])
    (ind:Π(B:U i),Π(a:B),Π(C:Π(u:B),Π(r:[Id B a u]),U i),Π(d:((C a) [refl a])),Π(v:B),Π(s:[Id B a v]), ((C v) s)),
    [Id A x z]
  := λ (A:U i)(x:A)(y:A)(z:A)(p:[Id A x y])(q:[Id A y z])
    (ind:Π(B:U i),Π(a:B),Π(C:Π(u:B),Π(r:[Id B a u]),U i),Π(d:((C a) [refl a])),Π(v:B),Π(s:[Id B a v]), ((C v) s)),
    ((((((ind A) y) [λ (z1:A), [λ (q1:[Id A y z1]), [Id A x z1]]]) p) z) q)
~~~

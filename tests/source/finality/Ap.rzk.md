Apply a function to a path by induction on that path.

~~~rzk
import Paths indPath [i] as ind
def ap [i] :
  Π (A:U i)(B:U i)(x:A)(y:A)(f:Π(t:A),B)(p:[Id A x y])
    (ind:Π(T:U i),Π(a:T),Π(C:Π(u:T),Π(r:[Id T a u]),U i),Π(d:((C a) [refl a])),Π(v:T),Π(s:[Id T a v]), ((C v) s)),
    [Id B (f x) (f y)]
  := λ (A:U i)(B:U i)(x:A)(y:A)(f:Π(t:A),B)(p:[Id A x y])
    (ind:Π(T:U i),Π(a:T),Π(C:Π(u:T),Π(r:[Id T a u]),U i),Π(d:((C a) [refl a])),Π(v:T),Π(s:[Id T a v]), ((C v) s)),
    ((((((ind A) x) [λ (z1:A), [λ (q1:[Id A x z1]), [Id B (f x) (f z1)]]]) [refl (f x)]) y) p)
~~~

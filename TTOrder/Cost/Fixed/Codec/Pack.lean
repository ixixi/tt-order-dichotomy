module

public import TTOrder.Cost.Fixed.Basic

/-! Fixed words for the three core shapes. The boundary state is zero
on both ends. The two boundary letters are distinct positions whenever
the input contains at least two letters. -/

@[expose] public section
namespace TTOrder.Fixed

variable {K : Type} [Field K] {D W : ℕ} [NeZero W]

namespace Codec

def layer (K : Type) [Field K] {p q : ℕ} (src : Fin p → Fin W)
    (dst : Fin q → Fin W) (f : Letter D W) : Encoding.Core K D p q :=
  fun x => Matrix.of fun i j => if f x (src i) = some (dst j) then 1 else 0

def first (K : Type) [Field K] (f : Letter D W) : Encoding.Core K D 1 W :=
  layer K (fun _ => 0) id f

def body (K : Type) [Field K] (f : Letter D W) : Encoding.Core K D W W :=
  layer K id id f

def last (K : Type) [Field K] (f : Letter D W) : Encoding.Core K D W 1 :=
  layer K id (fun _ => 0) f

end Codec

def firstBits (c : Encoding.Code K) (f : Letter D W) : List Bool :=
  (Encoding.entries (Codec.first K f)).flatMap c.put

def bodyBits (c : Encoding.Code K) (f : Letter D W) : List Bool :=
  (Encoding.entries (Codec.body K f)).flatMap c.put

def lastBits (c : Encoding.Code K) (f : Letter D W) : List Bool :=
  (Encoding.entries (Codec.last K f)).flatMap c.put

def pack (c : Encoding.Code K) (u : List (Letter D W)) : List Bool :=
  Encoding.natCode u.length ++
  (List.replicate u.length (Encoding.natCode D)).flatten ++
  (List.replicate (u.length - 1) (Encoding.natCode W)).flatten ++
  (List.range u.length).flatMap fun i =>
    let f := u.getD i default
    if i = 0 then firstBits c f else if i+1 = u.length then lastBits c f else bodyBits c f

end TTOrder.Fixed

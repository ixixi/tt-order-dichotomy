module

public import TTOrder.Cost.Fixed.Codec.Pack
public import TTOrder.Cost.Encoding.Order

/-! Recover the separate boundary and body codewords from the range
traversal. The same header works for both directions of the codec. -/

@[expose] public section
namespace TTOrder.Fixed

variable {K I : Type} [Field K] {D W : ℕ} [NeZero W]

namespace Codec

def prefixBits (d D W : ℕ) : List Bool :=
  Encoding.natCode d ++ (List.replicate d (Encoding.natCode D)).flatten ++
    (List.replicate (d-1) (Encoding.natCode W)).flatten

theorem getD_map {α : Type} (l : List α) (y d : α) :
    (List.range l.length).map (fun j => (l ++ [y]).getD j d) = l := by
  refine List.ext_getElem (by simp) ?_
  intro i _ hi
  rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp;omega),List.getElem_append_left hi]
  rfl

theorem flat_range {α : Type} (f : ℕ → List α) (d : ℕ) :
    (List.range (d+2)).flatMap f =
      f 0 ++ (List.range d).flatMap (fun j => f (j+1)) ++ f (d+1) := by
  rw [List.range_succ,List.range_succ_eq_map,List.flatMap_append,List.flatMap_cons,
    List.flatMap_map,List.flatMap_cons,List.flatMap_nil,List.append_nil]

omit [Field K] [NeZero W] in
theorem header {w : List I} (C : Train K (fun _ => D) w 1)
    (hb : ∀ j, 0 < j → j < w.length → C.bond j = W) :
    Encoding.header C = prefixBits w.length D W := by
  have hs : (Encoding.rights C).dropLast = List.replicate (w.length-1) W := by
    refine List.ext_getElem (by simp [Encoding.rights_length]) ?_
    intro j hj _
    have hl : j+1 < w.length := by
      rw [List.length_dropLast,Encoding.rights_length] at hj
      omega
    rw [List.getElem_dropLast,List.getElem_replicate]
    have h := Encoding.rights_get C (show j < w.length by omega)
    rw [List.getElem?_eq_getElem (by rw [Encoding.rights_length];omega),hb _ (by omega) hl] at h
    exact Option.some.inj h
  rw [Encoding.header,hs,List.map_const',List.flatMap_replicate,List.flatMap_replicate]
  rfl

end Codec

theorem pack_split (c : Encoding.Code K) (f : Letter D W) (u : List (Letter D W))
    (g : Letter D W) :
    pack c (f :: (u ++ [g])) =
      Codec.prefixBits (u.length+2) D W ++ firstBits c f ++
        u.flatMap (bodyBits c) ++ lastBits c g := by
  have hm :
      (List.range u.length).flatMap (fun i =>
        if i+1+1 = u.length+2 then lastBits c ((u ++ [g]).getD i default)
        else bodyBits c ((u ++ [g]).getD i default)) = u.flatMap (bodyBits c) := by
    refine Eq.trans ?_ (congrArg (List.flatMap (bodyBits c)) (Codec.getD_map u g default))
    rw [List.flatMap_map]
    apply List.flatMap_congr
    intro i hi
    exact ite_eq_right (by have := List.mem_range.mp hi;omega)
  have hg : (u ++ [g]).getD u.length default = g := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp),
      List.getElem_append_right le_rfl]
    simp
  simp only [pack,Codec.prefixBits,List.length_cons,List.length_append,List.length_nil,
    Codec.flat_range,List.getD_cons_succ,List.getD_cons_zero,Nat.succ_ne_zero,
    ite_false,ite_true,hg,hm,List.append_assoc]

end TTOrder.Fixed

import Extract
namespace Stack
-- In a triangle, one vertex is free but two cannot both take colour 0.
def triangle : Graph (Fin 3) where
  adj x y := x ≠ y
  symm := Ne.symm
  diam := by intro u v ne h; exact (h ne).elim
instance : DecidableRel triangle.adj := fun x y => inferInstanceAs (Decidable (x ≠ y))
#guard (extract triangle (fun _ : Fin 1 => 0)).isNone
#guard (extract triangle (fun i : Fin 2 => i.castSucc)).isSome
#guard dead triangle (fun i : Fin 2 => i.castSucc) (fun _ => 0)
#guard !(dead triangle (fun i : Fin 2 => i.castSucc) (fun i => i.castSucc))
end Stack

import Rate
namespace Stack
set_option maxHeartbeats 2000000

theorem absorb {p q t c d u w : Nat} (hu : 0 < u)
    (hw : w+1 = q*u^6) (gap : c*p^3 < d*q^2)
    (big : c*loss p t+2*d*q ≤ u) :
    c*(p*u^4+t*u^3)^3 ≤ d*w^2 := by
  have E := Nat.mul_le_mul_right (u^12) gap
  have F := Nat.mul_le_mul_right (u^11) big
  have G := Nat.mul_le_mul_left (2*d*q) (Nat.pow_le_pow_right hu (show 6 ≤ 11 by decide))
  have e : c*p^3*u^12+u^12 ≤ d*q^2*u^12 := by
    exact Nat.le_trans (Nat.le_of_eq (by grind : c*p^3*u^12+u^12=(c*p^3+1)*u^12)) E
  have f : c*loss p t*u^11+2*d*q*u^11 ≤ u^12 := by
    rw [← Nat.add_mul,show u^12 = u*u^11 by grind]
    exact F
  have g : d*q^2*u^12+d = d*w^2+2*d*q*u^6 := by
    rw [show d*q^2*u^12+d = d*(q*u^6)^2+d by grind,
        show d*w^2+2*d*q*u^6 = d*w^2+2*d*(q*u^6) by grind,← hw]
    grind
  refine Nat.le_trans (Nat.mul_le_mul_left c (cube p t hu)) ?_
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc]
  omega

theorem chooseScale {A H k t : Nat} (ha : 0 < A) (hh : 0 < H) (hk : cap A H t ≤ k) :
    ∃ u, t ≤ u ∧ cap A H u ≤ k ∧ k < cap A H (u+1) := by
  have grow : ∀ x, x ≤ cap A H x := by
    intro x
    have h : 0 < P A H := Nat.mul_pos (Nat.mul_pos (by decide) ha) hh
    by_cases e : 0 < x
    · have L := Nat.pow_le_pow_right e (show 1 ≤ 4 by decide)
      rw [Nat.pow_one] at L
      have G := Nat.le_mul_of_pos_left (x^4) h
      unfold cap; omega
    · omega
  obtain ⟨u,e,⟨ht,hc⟩,g⟩ := greatest (r:=k+1) (fun x => t ≤ x ∧ cap A H x ≤ k)
    ⟨t,by have := grow t;omega, Nat.le_refl _,hk⟩
  refine ⟨u,ht,hc,?_⟩
  have := grow (u+1)
  by_cases h : u+1 < k+1
  · have z := g (u+1) (Nat.lt_succ_self u) h
    omega
  · omega

-- Exact integer form of the leading constant: c/d is any strict
-- rational lower approximation to 8 / (27 (1 + log₂(77)/9)).
theorem shattering (a b c d : Nat) (hb : 0 < b) (ha : 77^b ≤ 2^a)
    (gap : 27*c*(9*b+a) < 8*d*(9*b)) :
    ∃ k₀ : Nat, ∀ k n : Nat, k₀ ≤ k → ∀ (G : Graph (Fin n)) (pin : Fin k → Fin n),
      (∀ a, Stable G pin a) → ∃ w : Nat, 2^w ≤ n ∧ c*k^3 ≤ d*w^2 := by
  let H := 9*b
  let A := 9*b+a
  have hh : 0 < H := by unfold H;omega
  have hp : 0 < A := by unfold A;omega
  let t := c*loss (P A H) (D A H)+2*d*Q A H+1
  refine ⟨cap A H t,?_⟩
  intro k n hk G pin sh
  obtain ⟨u,ht,lo,hi⟩ := chooseScale hp hh hk
  have hu : 0 < u := by unfold t at ht; omega
  have pos : 0 < bits A H u := Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) hp) hh) (Nat.pow_pos hu)
  have N := stable_bound G (finDeck n) pin sh pos (pay hb ha u) (Nat.le_trans (enough hh A u) lo)
  let w := Q A H*u^6-1
  have eq : w+1 = Q A H*u^6 := by
    have L : 0 < Q A H*u^6 := Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (by decide) hp) (Nat.pow_pos hh)) (Nat.pow_pos hu)
    unfold w;omega
  have exponent : bits A H u * levels H u = w+1 := by
    rw [eq]; unfold bits levels Q;grind
  change 2^(bits A H u * levels H u) ≤ n*2 at N
  rw [exponent,Nat.pow_succ] at N
  refine ⟨w,Nat.le_of_mul_le_mul_right N (by decide),?_⟩
  have h := Nat.le_trans (Nat.le_of_lt hi) (next_cap A H hu)
  exact Nat.le_trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left h 3))
    (absorb hu eq (leading hp hh gap) (Nat.le_trans (Nat.le_succ _) ht))

#print axioms shattering
end Stack

import Finite
namespace Stack
set_option maxHeartbeats 2000000
variable {H A a b u : Nat}

-- A block of b table words has H = 9b bits. Pay a bits for its class.
theorem record_bound (hb : 0 < b) (ha : 77^b ≤ 2^a) (s : Nat) :
    R s ≤ 2^((s/(9*b))*(9*b+a)+2*(9*b)) := by
  let z := s/(9*b)
  let t := s%(9*b)
  have ht : t < 9*b := Nat.mod_lt _ (by omega)
  have hs : s = 9*b*z+t := (Nat.div_add_mod s (9*b)).symm
  have E : s/9 = b*z+t/9 := by
    conv => lhs; rw [hs,Nat.mul_assoc,Nat.mul_add_div (by decide)]
  have F : s%9 = t%9 := by
    conv => lhs; rw [hs,Nat.mul_assoc,Nat.add_comm,Nat.add_mul_mod_self_left]
  have e : 77^(s/9) ≤ 2^(a*z+7*(t/9)) := by
    rw [E,Nat.pow_add,Nat.pow_mul,Nat.pow_add,Nat.pow_mul,Nat.pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ha z) (Nat.pow_le_pow_left (by decide) _)
  unfold R
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e)) ?_
  rw [← Nat.pow_add,← Nat.pow_add,F]
  apply Nat.pow_le_pow_right (by decide)
  change _ ≤ z*(9*b+a)+2*(9*b)
  rw [Nat.mul_add z,Nat.mul_comm z,Nat.mul_comm z a]
  omega

def price (A H u i : Nat) := i/H*A + (2*H+16*A*H^2) + 6*u
def levels (H u : Nat) := 2*H*u^2
def bits (A H u : Nat) := 4*A*H*u^4
theorem pay (hb : 0 < b) (ha : 77^b ≤ 2^a) (u : Nat) :
    Budget (bits (9*b+a) (9*b) u) (levels (9*b) u) (price (9*b+a) (9*b) u) := by
  let H := 9*b
  let A := 9*b+a
  have pos : 0 < H := by unfold H;omega
  constructor
  · intro i k le _
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right A (Nat.div_le_div_right le)) _) _
  intro s _
  have L : bits A H u * (levels H u - 1) * 2 ≤ 2^(16*A*H^2+6*u) := by
    refine Nat.le_trans (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left (bits A H u)
      (Nat.sub_le (levels H u) 1))) ?_
    rw [show bits A H u * levels H u * 2 = (16*A*H^2)*u^6 by unfold bits levels; grind,
        Nat.pow_add,Nat.mul_comm 6 u,Nat.pow_mul 2 u]
    exact Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _)
  change bits A H u * R s * (levels H u - 1) * 2 ≤ 2^(price A H u (s+1))
  rw [Nat.mul_right_comm (bits A H u) (R s), Nat.mul_right_comm _ (R s)]
  refine Nat.le_trans (Nat.mul_le_mul L (record_bound hb ha s)) ?_
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change _ + (s/H*A+2*H) ≤ (s+1)/H*A + (2*H+16*A*H^2) + 6*u
  have e : s/H*A ≤ (s+1)/H*A := Nat.mul_le_mul_right A (Nat.div_le_div_right (c:=H) (Nat.le_succ s))
  omega

theorem area (_h : 0 < H) (A u m i : Nat) :
    2*H*K m (price A H u) i ≤
    2*H*(m+2) + 2*H*i*(5+(2*H+16*A*H^2)+6*u) + A*i^2 := by
  induction i with
  | zero => simp [K]
  | succ i ih =>
    rw [K,Nat.mul_add,Nat.mul_add]
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add ih (Nat.le_refl _)) (Nat.le_refl _)) ?_
    have E := Nat.mul_le_mul_right (2*A) (Nat.mul_div_le i H)
    let F := 2*H*(m+2) + 2*H*i*(5+(2*H+16*A*H^2)+6*u) + A*i^2
    change F + 2*H*5 + 2*H*price A H u i ≤ _
    rw [show 2*H*price A H u i = H*(i/H)*(2*A)+2*H*(2*H+16*A*H^2+6*u)
      by unfold price; grind]
    refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right E _) _) ?_
    apply Nat.le.intro (k:=A)
    unfold F
    grind

def P (A H : Nat) := 6*A*H
def Q (A H : Nat) := 8*A*H^2
def Z (A H : Nat) := 2*H*(5+2*H+16*A*H^2)
def cap (A H u : Nat) := P A H*u^4 + 12*H*u^3 + Z A H*u^2 + 2
def D (A H : Nat) := 15*P A H + 96*H + 4*Z A H + 2

theorem enough (h : 0 < H) (A u : Nat) :
    K (bits A H u) (price A H u) (levels H u) ≤ cap A H u := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2) h)
  refine Nat.le_trans (area h A u _ _) (Nat.le_of_eq ?_)
  unfold bits levels cap Z P
  grind

theorem next_cap (A H : Nat) (p : 0 < u) :
    cap A H (u+1) ≤ P A H*u^4+D A H*u^3 := by
  have h0 := Nat.pow_le_pow_right p (show 0 ≤ 3 by decide)
  have h1 := Nat.pow_le_pow_right p (show 1 ≤ 3 by decide)
  have h2 := Nat.pow_le_pow_right p (show 2 ≤ 3 by decide)
  let a := 4*P A H+36*H+2*Z A H
  let b := 6*P A H+36*H+Z A H
  let c := P A H+12*H+Z A H+2
  rw [show cap A H (u+1) = P A H*u^4+(4*P A H+12*H)*u^3+
    a*u^1+b*u^2+c*u^0 by unfold cap a b c; grind]
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left a h1) _) (Nat.mul_le_mul_left b h2))
    (Nat.mul_le_mul_left c h0)) (Nat.le_of_eq ?_)
  unfold a b c D
  grind

def loss (p d : Nat) := 3*p^2*d+3*p*d^2+d^3
theorem cube (p d : Nat) (hu : 0 < u) :
    (p*u^4+d*u^3)^3 ≤ p^3*u^12 + loss p d*u^11 := by
  rw [show (p*u^4+d*u^3)^3 = p^3*u^12 + 3*p^2*d*u^11 + 3*p*d^2*u^10 + d^3*u^9 by grind]
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left
    (Nat.mul_le_mul_left (3*p*d^2) (Nat.pow_le_pow_right hu (show 10 ≤ 11 by decide))) _)
    (Nat.mul_le_mul_left (d^3) (Nat.pow_le_pow_right hu (show 9 ≤ 11 by decide)))) (Nat.le_of_eq ?_)
  unfold loss
  grind

theorem leading {c d : Nat} (ha : 0 < A) (hh : 0 < H) (e : 27*c*A < 8*d*H) :
    c*(P A H)^3 < d*(Q A H)^2 := by
  have t := Nat.mul_lt_mul_of_pos_right e
    (Nat.mul_pos (Nat.mul_pos (show 0 < 8 by decide) (Nat.pow_pos (n:=2) ha))
      (Nat.pow_pos (n:=3) hh))
  unfold P Q
  rw [show c*(6*A*H)^3 = 27*c*A*(8*A^2*H^3) by grind,
      show d*(8*A*H^2)^2 = 8*d*H*(8*A^2*H^3) by grind]
  exact t
end Stack

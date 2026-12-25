import Base
namespace MC
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {V : Type} {G : Graph V}

noncomputable def H0 (G : Graph V) (x : V) (p : Fin 4 → V) := J G x (p 0)
noncomputable def H1 (G : Graph V) (x : V) (p : Fin 4 → V) := J G (H0 G x p) (p 1)
noncomputable def H2 (G : Graph V) (x : V) (p : Fin 4 → V) := J G (H1 G x p) (p 2)
noncomputable def H3 (G : Graph V) (x : V) (p : Fin 4 → V) := J G (H2 G x p) (p 3)
noncomputable def H4 (G : Graph V) (x : V) (p : Fin 4 → V) := J G (H0 G x p) (H3 G x p)
def HOK (G : Graph V) (x : V) (p : Fin 4 → V) : Prop :=
  Gate G x (p 0) ∧
  Gate G (H0 G x p) (p 1) ∧
  Gate G (H1 G x p) (p 2) ∧
  Gate G (H2 G x p) (p 3) ∧
  Gate G (H0 G x p) (H3 G x p)
theorem HLegal (x : V) (p : Fin 4 → V)
    (w : ∀ c : Fin 4 → C, ∃ f, Proper G f ∧ f x = 2 ∧ ∀ i, f (p i) = c i) :
    HOK G x p := by
  have g0 : Gate G x (p 0) := by
    apply legal
    · obtain ⟨f,hf,hx,hp⟩ := w (fun i : Fin 4 => match i.val with | 0 => 2 | 1 => 0 | 2 => 0 | _ => 0)
      refine ⟨f,hf,?_⟩
      have check : (2 : C) = (2 : C) := by decide +kernel
      simp only [hx, hp 0] at ⊢
      all_goals exact check 
    · obtain ⟨f,hf,hx,hp⟩ := w (fun i : Fin 4 => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | _ => 0)
      refine ⟨f,hf,?_⟩
      have check : (2 : C) ≠ (0 : C) := by decide +kernel
      simp only [hx, hp 0] at ⊢
      all_goals exact check 
  have g1 : Gate G (H0 G x p) (p 1) := by
    apply legal
    · obtain ⟨f,hf,hx,hp⟩ := w (fun i : Fin 4 => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | _ => 0)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (2 : C) ∧ z0 ≠ (0 : C) → z0 = (1 : C) := by decide +kernel
      have e0 : (f (H0 G x p)) ≠ (f x) ∧ (f (H0 G x p)) ≠ (f (p 0)) := g0.out hf
      simp only [hx, hp 0, hp 1] at e0 ⊢
      all_goals exact check (f (H0 G x p)) e0
    · obtain ⟨f,hf,hx,hp⟩ := w (fun i : Fin 4 => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | _ => 0)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (2 : C) ∧ z0 ≠ (0 : C) → z0 ≠ (0 : C) := by decide +kernel
      have e0 : (f (H0 G x p)) ≠ (f x) ∧ (f (H0 G x p)) ≠ (f (p 0)) := g0.out hf
      simp only [hx, hp 0, hp 1] at e0 ⊢
      all_goals exact check (f (H0 G x p)) e0
  have g2 : Gate G (H1 G x p) (p 2) := by
    apply legal
    · obtain ⟨f,hf,hx,hp⟩ := w (fun i : Fin 4 => match i.val with | 0 => 0 | 1 => 0 | 2 => 2 | _ => 0)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (2 : C) ∧ z0 ≠ (0 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → z1 = (2 : C) := by decide +kernel
      have e0 : (f (H0 G x p)) ≠ (f x) ∧ (f (H0 G x p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (H1 G x p)) ≠ (f (H0 G x p)) ∧ (f (H1 G x p)) ≠ (f (p 1)) := g1.out hf
      simp only [hx, hp 0, hp 1, hp 2] at e0 e1 ⊢
      all_goals exact check (f (H0 G x p)) e0 (f (H1 G x p)) e1
    · obtain ⟨f,hf,hx,hp⟩ := w (fun i : Fin 4 => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | _ => 0)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (2 : C) ∧ z0 ≠ (0 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → z1 ≠ (0 : C) := by decide +kernel
      have e0 : (f (H0 G x p)) ≠ (f x) ∧ (f (H0 G x p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (H1 G x p)) ≠ (f (H0 G x p)) ∧ (f (H1 G x p)) ≠ (f (p 1)) := g1.out hf
      simp only [hx, hp 0, hp 1, hp 2] at e0 e1 ⊢
      all_goals exact check (f (H0 G x p)) e0 (f (H1 G x p)) e1
  have g3 : Gate G (H2 G x p) (p 3) := by
    apply legal
    · obtain ⟨f,hf,hx,hp⟩ := w (fun i : Fin 4 => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | _ => 1)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (2 : C) ∧ z0 ≠ (0 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → ∀ z2 : C, z2 ≠ z1 ∧ z2 ≠ (0 : C) → z2 = (1 : C) := by decide +kernel
      have e0 : (f (H0 G x p)) ≠ (f x) ∧ (f (H0 G x p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (H1 G x p)) ≠ (f (H0 G x p)) ∧ (f (H1 G x p)) ≠ (f (p 1)) := g1.out hf
      have e2 : (f (H2 G x p)) ≠ (f (H1 G x p)) ∧ (f (H2 G x p)) ≠ (f (p 2)) := g2.out hf
      simp only [hx, hp 0, hp 1, hp 2, hp 3] at e0 e1 e2 ⊢
      all_goals exact check (f (H0 G x p)) e0 (f (H1 G x p)) e1 (f (H2 G x p)) e2
    · obtain ⟨f,hf,hx,hp⟩ := w (fun i : Fin 4 => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | _ => 0)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (2 : C) ∧ z0 ≠ (0 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → ∀ z2 : C, z2 ≠ z1 ∧ z2 ≠ (0 : C) → z2 ≠ (0 : C) := by decide +kernel
      have e0 : (f (H0 G x p)) ≠ (f x) ∧ (f (H0 G x p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (H1 G x p)) ≠ (f (H0 G x p)) ∧ (f (H1 G x p)) ≠ (f (p 1)) := g1.out hf
      have e2 : (f (H2 G x p)) ≠ (f (H1 G x p)) ∧ (f (H2 G x p)) ≠ (f (p 2)) := g2.out hf
      simp only [hx, hp 0, hp 1, hp 2, hp 3] at e0 e1 e2 ⊢
      all_goals exact check (f (H0 G x p)) e0 (f (H1 G x p)) e1 (f (H2 G x p)) e2
  have g4 : Gate G (H0 G x p) (H3 G x p) := by
    apply legal
    · obtain ⟨f,hf,hx,hp⟩ := w (fun i : Fin 4 => match i.val with | 0 => 0 | 1 => 0 | 2 => 1 | _ => 2)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (2 : C) ∧ z0 ≠ (0 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → ∀ z2 : C, z2 ≠ z1 ∧ z2 ≠ (1 : C) → ∀ z3 : C, z3 ≠ z2 ∧ z3 ≠ (2 : C) → z0 = z3 := by decide +kernel
      have e0 : (f (H0 G x p)) ≠ (f x) ∧ (f (H0 G x p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (H1 G x p)) ≠ (f (H0 G x p)) ∧ (f (H1 G x p)) ≠ (f (p 1)) := g1.out hf
      have e2 : (f (H2 G x p)) ≠ (f (H1 G x p)) ∧ (f (H2 G x p)) ≠ (f (p 2)) := g2.out hf
      have e3 : (f (H3 G x p)) ≠ (f (H2 G x p)) ∧ (f (H3 G x p)) ≠ (f (p 3)) := g3.out hf
      simp only [hx, hp 0, hp 1, hp 2, hp 3] at e0 e1 e2 e3 ⊢
      all_goals exact check (f (H0 G x p)) e0 (f (H1 G x p)) e1 (f (H2 G x p)) e2 (f (H3 G x p)) e3
    · obtain ⟨f,hf,hx,hp⟩ := w (fun i : Fin 4 => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | _ => 0)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (2 : C) ∧ z0 ≠ (0 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → ∀ z2 : C, z2 ≠ z1 ∧ z2 ≠ (0 : C) → ∀ z3 : C, z3 ≠ z2 ∧ z3 ≠ (0 : C) → z0 ≠ z3 := by decide +kernel
      have e0 : (f (H0 G x p)) ≠ (f x) ∧ (f (H0 G x p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (H1 G x p)) ≠ (f (H0 G x p)) ∧ (f (H1 G x p)) ≠ (f (p 1)) := g1.out hf
      have e2 : (f (H2 G x p)) ≠ (f (H1 G x p)) ∧ (f (H2 G x p)) ≠ (f (p 2)) := g2.out hf
      have e3 : (f (H3 G x p)) ≠ (f (H2 G x p)) ∧ (f (H3 G x p)) ≠ (f (p 3)) := g3.out hf
      simp only [hx, hp 0, hp 1, hp 2, hp 3] at e0 e1 e2 e3 ⊢
      all_goals exact check (f (H0 G x p)) e0 (f (H1 G x p)) e1 (f (H2 G x p)) e2 (f (H3 G x p)) e3
  exact ⟨g0,g1,g2,g3,g4⟩
theorem idle {x : V} {p : Fin 4 → V} {f : V → C} (ok : HOK G x p) (hf : Proper G f) 
    (hp : ∀ i, f (p i) = (fun i : Fin 4 => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | _ => 0) i) : f (H4 G x p) = 0 := by
  obtain ⟨g0,g1,g2,g3,g4⟩ := ok
  have check : ∀ v : C, ∀ z0 : C, z0 ≠ v ∧ z0 ≠ (0 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → ∀ z2 : C, z2 ≠ z1 ∧ z2 ≠ (0 : C) → ∀ z3 : C, z3 ≠ z2 ∧ z3 ≠ (0 : C) → ∀ z4 : C, z4 ≠ z0 ∧ z4 ≠ z3 → z4 = 0 := by decide +kernel
  have e0 : (f (H0 G x p)) ≠ (f x) ∧ (f (H0 G x p)) ≠ (f (p 0)) := g0.out hf
  have e1 : (f (H1 G x p)) ≠ (f (H0 G x p)) ∧ (f (H1 G x p)) ≠ (f (p 1)) := g1.out hf
  have e2 : (f (H2 G x p)) ≠ (f (H1 G x p)) ∧ (f (H2 G x p)) ≠ (f (p 2)) := g2.out hf
  have e3 : (f (H3 G x p)) ≠ (f (H2 G x p)) ∧ (f (H3 G x p)) ≠ (f (p 3)) := g3.out hf
  have e4 : (f (H4 G x p)) ≠ (f (H0 G x p)) ∧ (f (H4 G x p)) ≠ (f (H3 G x p)) := g4.out hf
  simp only [hp 0, hp 1, hp 2, hp 3] at e0 e1 e2 e3 e4 ⊢
  all_goals exact check (f x) (f (H0 G x p)) e0 (f (H1 G x p)) e1 (f (H2 G x p)) e2 (f (H3 G x p)) e3 (f (H4 G x p)) e4
theorem leftRail {x : V} {p : Fin 4 → V} {f : V → C} (ok : HOK G x p) (hf : Proper G f) 
    (hp : ∀ i, f (p i) = (fun i : Fin 4 => match i.val with | 0 => 1 | 1 => 0 | 2 => 0 | _ => 0) i) : (f x = 0 → f (H4 G x p) = 0) ∧ (f (H4 G x p) = 0 → f x ≠ 2) := by
  obtain ⟨g0,g1,g2,g3,g4⟩ := ok
  have check : ∀ v : C, ∀ z0 : C, z0 ≠ v ∧ z0 ≠ (1 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → ∀ z2 : C, z2 ≠ z1 ∧ z2 ≠ (0 : C) → ∀ z3 : C, z3 ≠ z2 ∧ z3 ≠ (0 : C) → ∀ z4 : C, z4 ≠ z0 ∧ z4 ≠ z3 → (v = 0 → z4 = 0) ∧ (z4 = 0 → v ≠ 2) := by decide +kernel
  have e0 : (f (H0 G x p)) ≠ (f x) ∧ (f (H0 G x p)) ≠ (f (p 0)) := g0.out hf
  have e1 : (f (H1 G x p)) ≠ (f (H0 G x p)) ∧ (f (H1 G x p)) ≠ (f (p 1)) := g1.out hf
  have e2 : (f (H2 G x p)) ≠ (f (H1 G x p)) ∧ (f (H2 G x p)) ≠ (f (p 2)) := g2.out hf
  have e3 : (f (H3 G x p)) ≠ (f (H2 G x p)) ∧ (f (H3 G x p)) ≠ (f (p 3)) := g3.out hf
  have e4 : (f (H4 G x p)) ≠ (f (H0 G x p)) ∧ (f (H4 G x p)) ≠ (f (H3 G x p)) := g4.out hf
  simp only [hp 0, hp 1, hp 2, hp 3] at e0 e1 e2 e3 e4 ⊢
  all_goals exact check (f x) (f (H0 G x p)) e0 (f (H1 G x p)) e1 (f (H2 G x p)) e2 (f (H3 G x p)) e3 (f (H4 G x p)) e4
theorem rightRail {x : V} {p : Fin 4 → V} {f : V → C} (ok : HOK G x p) (hf : Proper G f) 
    (hp : ∀ i, f (p i) = (fun i : Fin 4 => match i.val with | 0 => 2 | 1 => 0 | 2 => 0 | _ => 0) i) : (f x = 0 → f (H4 G x p) = 0) ∧ (f (H4 G x p) = 0 → f x ≠ 1) := by
  obtain ⟨g0,g1,g2,g3,g4⟩ := ok
  have check : ∀ v : C, ∀ z0 : C, z0 ≠ v ∧ z0 ≠ (2 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → ∀ z2 : C, z2 ≠ z1 ∧ z2 ≠ (0 : C) → ∀ z3 : C, z3 ≠ z2 ∧ z3 ≠ (0 : C) → ∀ z4 : C, z4 ≠ z0 ∧ z4 ≠ z3 → (v = 0 → z4 = 0) ∧ (z4 = 0 → v ≠ 1) := by decide +kernel
  have e0 : (f (H0 G x p)) ≠ (f x) ∧ (f (H0 G x p)) ≠ (f (p 0)) := g0.out hf
  have e1 : (f (H1 G x p)) ≠ (f (H0 G x p)) ∧ (f (H1 G x p)) ≠ (f (p 1)) := g1.out hf
  have e2 : (f (H2 G x p)) ≠ (f (H1 G x p)) ∧ (f (H2 G x p)) ≠ (f (p 2)) := g2.out hf
  have e3 : (f (H3 G x p)) ≠ (f (H2 G x p)) ∧ (f (H3 G x p)) ≠ (f (p 3)) := g3.out hf
  have e4 : (f (H4 G x p)) ≠ (f (H0 G x p)) ∧ (f (H4 G x p)) ≠ (f (H3 G x p)) := g4.out hf
  simp only [hp 0, hp 1, hp 2, hp 3] at e0 e1 e2 e3 e4 ⊢
  all_goals exact check (f x) (f (H0 G x p)) e0 (f (H1 G x p)) e1 (f (H2 G x p)) e2 (f (H3 G x p)) e3 (f (H4 G x p)) e4
theorem cal0 {x : V} {p : Fin 4 → V} {f : V → C} (ok : HOK G x p) (hf : Proper G f) (hx : f x = 2)
    (hp : ∀ i, f (p i) = (fun i : Fin 4 => match i.val with | 0 => 0 | 1 => 2 | 2 => 2 | _ => 0) i) : f (H4 G x p) = 0 := by
  obtain ⟨g0,g1,g2,g3,g4⟩ := ok
  have check : ∀ z0 : C, z0 ≠ (2 : C) ∧ z0 ≠ (0 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (2 : C) → ∀ z2 : C, z2 ≠ z1 ∧ z2 ≠ (2 : C) → ∀ z3 : C, z3 ≠ z2 ∧ z3 ≠ (0 : C) → ∀ z4 : C, z4 ≠ z0 ∧ z4 ≠ z3 → z4 = 0 := by decide +kernel
  have e0 : (f (H0 G x p)) ≠ (f x) ∧ (f (H0 G x p)) ≠ (f (p 0)) := g0.out hf
  have e1 : (f (H1 G x p)) ≠ (f (H0 G x p)) ∧ (f (H1 G x p)) ≠ (f (p 1)) := g1.out hf
  have e2 : (f (H2 G x p)) ≠ (f (H1 G x p)) ∧ (f (H2 G x p)) ≠ (f (p 2)) := g2.out hf
  have e3 : (f (H3 G x p)) ≠ (f (H2 G x p)) ∧ (f (H3 G x p)) ≠ (f (p 3)) := g3.out hf
  have e4 : (f (H4 G x p)) ≠ (f (H0 G x p)) ∧ (f (H4 G x p)) ≠ (f (H3 G x p)) := g4.out hf
  simp only [hx, hp 0, hp 1, hp 2, hp 3] at e0 e1 e2 e3 e4 ⊢
  all_goals exact check (f (H0 G x p)) e0 (f (H1 G x p)) e1 (f (H2 G x p)) e2 (f (H3 G x p)) e3 (f (H4 G x p)) e4
theorem cal1 {x : V} {p : Fin 4 → V} {f : V → C} (ok : HOK G x p) (hf : Proper G f) (hx : f x = 2)
    (hp : ∀ i, f (p i) = (fun i : Fin 4 => match i.val with | 0 => 1 | 1 => 2 | 2 => 2 | _ => 1) i) : f (H4 G x p) = 1 := by
  obtain ⟨g0,g1,g2,g3,g4⟩ := ok
  have check : ∀ z0 : C, z0 ≠ (2 : C) ∧ z0 ≠ (1 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (2 : C) → ∀ z2 : C, z2 ≠ z1 ∧ z2 ≠ (2 : C) → ∀ z3 : C, z3 ≠ z2 ∧ z3 ≠ (1 : C) → ∀ z4 : C, z4 ≠ z0 ∧ z4 ≠ z3 → z4 = 1 := by decide +kernel
  have e0 : (f (H0 G x p)) ≠ (f x) ∧ (f (H0 G x p)) ≠ (f (p 0)) := g0.out hf
  have e1 : (f (H1 G x p)) ≠ (f (H0 G x p)) ∧ (f (H1 G x p)) ≠ (f (p 1)) := g1.out hf
  have e2 : (f (H2 G x p)) ≠ (f (H1 G x p)) ∧ (f (H2 G x p)) ≠ (f (p 2)) := g2.out hf
  have e3 : (f (H3 G x p)) ≠ (f (H2 G x p)) ∧ (f (H3 G x p)) ≠ (f (p 3)) := g3.out hf
  have e4 : (f (H4 G x p)) ≠ (f (H0 G x p)) ∧ (f (H4 G x p)) ≠ (f (H3 G x p)) := g4.out hf
  simp only [hx, hp 0, hp 1, hp 2, hp 3] at e0 e1 e2 e3 e4 ⊢
  all_goals exact check (f (H0 G x p)) e0 (f (H1 G x p)) e1 (f (H2 G x p)) e2 (f (H3 G x p)) e3 (f (H4 G x p)) e4
noncomputable def M0 (G : Graph V) (x _y : V) (p : Fin 6 → V) := J G x (p 0)
noncomputable def M1 (G : Graph V) (x y : V) (p : Fin 6 → V) := J G (M0 G x y p) (p 1)
noncomputable def M2 (G : Graph V) (_x y : V) (p : Fin 6 → V) := J G y (p 3)
noncomputable def M3 (G : Graph V) (x y : V) (p : Fin 6 → V) := J G (M2 G x y p) (p 4)
noncomputable def M4 (G : Graph V) (x y : V) (p : Fin 6 → V) := J G (M3 G x y p) (p 5)
noncomputable def M5 (G : Graph V) (x y : V) (p : Fin 6 → V) := J G (M1 G x y p) (M4 G x y p)
noncomputable def M6 (G : Graph V) (x y : V) (p : Fin 6 → V) := J G (M5 G x y p) (p 2)
noncomputable def M7 (G : Graph V) (x y : V) (p : Fin 6 → V) := J G (M6 G x y p) y
noncomputable def M8 (G : Graph V) (x y : V) (p : Fin 6 → V) := J G x (M5 G x y p)
noncomputable def M9 (G : Graph V) (x y : V) (p : Fin 6 → V) := J G (M7 G x y p) (M8 G x y p)
def MOK (G : Graph V) (x y : V) (p : Fin 6 → V) : Prop :=
  Gate G x (p 0) ∧
  Gate G (M0 G x y p) (p 1) ∧
  Gate G y (p 3) ∧
  Gate G (M2 G x y p) (p 4) ∧
  Gate G (M3 G x y p) (p 5) ∧
  Gate G (M1 G x y p) (M4 G x y p) ∧
  Gate G (M5 G x y p) (p 2) ∧
  Gate G (M6 G x y p) y ∧
  Gate G x (M5 G x y p) ∧
  Gate G (M7 G x y p) (M8 G x y p)
theorem MLegal (x y : V) (p : Fin 6 → V)
    (w : ∀ c : Fin 6 → C, ∃ f, Proper G f ∧ f x = 0 ∧ f y = 1 ∧ ∀ i, f (p i) = c i) :
    MOK G x y p := by
  have g0 : Gate G x (p 0) := by
    apply legal
    · obtain ⟨f,hf,hx,hy,hp⟩ := w (fun i : Fin 6 => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 0)
      refine ⟨f,hf,?_⟩
      have check : (0 : C) = (0 : C) := by decide +kernel
      simp only [hx, hp 0] at ⊢
      all_goals exact check 
    · obtain ⟨f,hf,hx,hy,hp⟩ := w (fun i : Fin 6 => match i.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 0)
      refine ⟨f,hf,?_⟩
      have check : (0 : C) ≠ (1 : C) := by decide +kernel
      simp only [hx, hp 0] at ⊢
      all_goals exact check 
  have g1 : Gate G (M0 G x y p) (p 1) := by
    apply legal
    · obtain ⟨f,hf,hx,hy,hp⟩ := w (fun i : Fin 6 => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 0)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (0 : C) ∧ z0 ≠ (1 : C) → z0 = (2 : C) := by decide +kernel
      have e0 : (f (M0 G x y p)) ≠ (f x) ∧ (f (M0 G x y p)) ≠ (f (p 0)) := g0.out hf
      simp only [hx, hp 0, hp 1] at e0 ⊢
      all_goals exact check (f (M0 G x y p)) e0
    · obtain ⟨f,hf,hx,hy,hp⟩ := w (fun i : Fin 6 => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 0)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (0 : C) ∧ z0 ≠ (0 : C) → z0 ≠ (0 : C) := by decide +kernel
      have e0 : (f (M0 G x y p)) ≠ (f x) ∧ (f (M0 G x y p)) ≠ (f (p 0)) := g0.out hf
      simp only [hx, hp 0, hp 1] at e0 ⊢
      all_goals exact check (f (M0 G x y p)) e0
  have g2 : Gate G y (p 3) := by
    apply legal
    · obtain ⟨f,hf,hx,hy,hp⟩ := w (fun i : Fin 6 => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 0 | _ => 0)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (0 : C) ∧ z0 ≠ (0 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → (1 : C) = (1 : C) := by decide +kernel
      have e0 : (f (M0 G x y p)) ≠ (f x) ∧ (f (M0 G x y p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (M1 G x y p)) ≠ (f (M0 G x y p)) ∧ (f (M1 G x y p)) ≠ (f (p 1)) := g1.out hf
      simp only [hx, hy, hp 0, hp 1, hp 3] at e0 e1 ⊢
      all_goals exact check (f (M0 G x y p)) e0 (f (M1 G x y p)) e1
    · obtain ⟨f,hf,hx,hy,hp⟩ := w (fun i : Fin 6 => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 0)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (0 : C) ∧ z0 ≠ (0 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → (1 : C) ≠ (0 : C) := by decide +kernel
      have e0 : (f (M0 G x y p)) ≠ (f x) ∧ (f (M0 G x y p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (M1 G x y p)) ≠ (f (M0 G x y p)) ∧ (f (M1 G x y p)) ≠ (f (p 1)) := g1.out hf
      simp only [hx, hy, hp 0, hp 1, hp 3] at e0 e1 ⊢
      all_goals exact check (f (M0 G x y p)) e0 (f (M1 G x y p)) e1
  have g3 : Gate G (M2 G x y p) (p 4) := by
    apply legal
    · obtain ⟨f,hf,hx,hy,hp⟩ := w (fun i : Fin 6 => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 2 | _ => 0)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (0 : C) ∧ z0 ≠ (0 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → ∀ z2 : C, z2 ≠ (1 : C) ∧ z2 ≠ (0 : C) → z2 = (2 : C) := by decide +kernel
      have e0 : (f (M0 G x y p)) ≠ (f x) ∧ (f (M0 G x y p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (M1 G x y p)) ≠ (f (M0 G x y p)) ∧ (f (M1 G x y p)) ≠ (f (p 1)) := g1.out hf
      have e2 : (f (M2 G x y p)) ≠ (f y) ∧ (f (M2 G x y p)) ≠ (f (p 3)) := g2.out hf
      simp only [hx, hy, hp 0, hp 1, hp 3, hp 4] at e0 e1 e2 ⊢
      all_goals exact check (f (M0 G x y p)) e0 (f (M1 G x y p)) e1 (f (M2 G x y p)) e2
    · obtain ⟨f,hf,hx,hy,hp⟩ := w (fun i : Fin 6 => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 0)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (0 : C) ∧ z0 ≠ (0 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → ∀ z2 : C, z2 ≠ (1 : C) ∧ z2 ≠ (0 : C) → z2 ≠ (0 : C) := by decide +kernel
      have e0 : (f (M0 G x y p)) ≠ (f x) ∧ (f (M0 G x y p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (M1 G x y p)) ≠ (f (M0 G x y p)) ∧ (f (M1 G x y p)) ≠ (f (p 1)) := g1.out hf
      have e2 : (f (M2 G x y p)) ≠ (f y) ∧ (f (M2 G x y p)) ≠ (f (p 3)) := g2.out hf
      simp only [hx, hy, hp 0, hp 1, hp 3, hp 4] at e0 e1 e2 ⊢
      all_goals exact check (f (M0 G x y p)) e0 (f (M1 G x y p)) e1 (f (M2 G x y p)) e2
  have g4 : Gate G (M3 G x y p) (p 5) := by
    apply legal
    · obtain ⟨f,hf,hx,hy,hp⟩ := w (fun i : Fin 6 => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 1)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (0 : C) ∧ z0 ≠ (0 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → ∀ z2 : C, z2 ≠ (1 : C) ∧ z2 ≠ (0 : C) → ∀ z3 : C, z3 ≠ z2 ∧ z3 ≠ (0 : C) → z3 = (1 : C) := by decide +kernel
      have e0 : (f (M0 G x y p)) ≠ (f x) ∧ (f (M0 G x y p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (M1 G x y p)) ≠ (f (M0 G x y p)) ∧ (f (M1 G x y p)) ≠ (f (p 1)) := g1.out hf
      have e2 : (f (M2 G x y p)) ≠ (f y) ∧ (f (M2 G x y p)) ≠ (f (p 3)) := g2.out hf
      have e3 : (f (M3 G x y p)) ≠ (f (M2 G x y p)) ∧ (f (M3 G x y p)) ≠ (f (p 4)) := g3.out hf
      simp only [hx, hy, hp 0, hp 1, hp 3, hp 4, hp 5] at e0 e1 e2 e3 ⊢
      all_goals exact check (f (M0 G x y p)) e0 (f (M1 G x y p)) e1 (f (M2 G x y p)) e2 (f (M3 G x y p)) e3
    · obtain ⟨f,hf,hx,hy,hp⟩ := w (fun i : Fin 6 => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 0)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (0 : C) ∧ z0 ≠ (0 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → ∀ z2 : C, z2 ≠ (1 : C) ∧ z2 ≠ (0 : C) → ∀ z3 : C, z3 ≠ z2 ∧ z3 ≠ (0 : C) → z3 ≠ (0 : C) := by decide +kernel
      have e0 : (f (M0 G x y p)) ≠ (f x) ∧ (f (M0 G x y p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (M1 G x y p)) ≠ (f (M0 G x y p)) ∧ (f (M1 G x y p)) ≠ (f (p 1)) := g1.out hf
      have e2 : (f (M2 G x y p)) ≠ (f y) ∧ (f (M2 G x y p)) ≠ (f (p 3)) := g2.out hf
      have e3 : (f (M3 G x y p)) ≠ (f (M2 G x y p)) ∧ (f (M3 G x y p)) ≠ (f (p 4)) := g3.out hf
      simp only [hx, hy, hp 0, hp 1, hp 3, hp 4, hp 5] at e0 e1 e2 e3 ⊢
      all_goals exact check (f (M0 G x y p)) e0 (f (M1 G x y p)) e1 (f (M2 G x y p)) e2 (f (M3 G x y p)) e3
  have g5 : Gate G (M1 G x y p) (M4 G x y p) := by
    apply legal
    · obtain ⟨f,hf,hx,hy,hp⟩ := w (fun i : Fin 6 => match i.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | _ => 2)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (0 : C) ∧ z0 ≠ (1 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → ∀ z2 : C, z2 ≠ (1 : C) ∧ z2 ≠ (0 : C) → ∀ z3 : C, z3 ≠ z2 ∧ z3 ≠ (1 : C) → ∀ z4 : C, z4 ≠ z3 ∧ z4 ≠ (2 : C) → z1 = z4 := by decide +kernel
      have e0 : (f (M0 G x y p)) ≠ (f x) ∧ (f (M0 G x y p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (M1 G x y p)) ≠ (f (M0 G x y p)) ∧ (f (M1 G x y p)) ≠ (f (p 1)) := g1.out hf
      have e2 : (f (M2 G x y p)) ≠ (f y) ∧ (f (M2 G x y p)) ≠ (f (p 3)) := g2.out hf
      have e3 : (f (M3 G x y p)) ≠ (f (M2 G x y p)) ∧ (f (M3 G x y p)) ≠ (f (p 4)) := g3.out hf
      have e4 : (f (M4 G x y p)) ≠ (f (M3 G x y p)) ∧ (f (M4 G x y p)) ≠ (f (p 5)) := g4.out hf
      simp only [hx, hy, hp 0, hp 1, hp 3, hp 4, hp 5] at e0 e1 e2 e3 e4 ⊢
      all_goals exact check (f (M0 G x y p)) e0 (f (M1 G x y p)) e1 (f (M2 G x y p)) e2 (f (M3 G x y p)) e3 (f (M4 G x y p)) e4
    · obtain ⟨f,hf,hx,hy,hp⟩ := w (fun i : Fin 6 => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 2)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (0 : C) ∧ z0 ≠ (0 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → ∀ z2 : C, z2 ≠ (1 : C) ∧ z2 ≠ (0 : C) → ∀ z3 : C, z3 ≠ z2 ∧ z3 ≠ (0 : C) → ∀ z4 : C, z4 ≠ z3 ∧ z4 ≠ (2 : C) → z1 ≠ z4 := by decide +kernel
      have e0 : (f (M0 G x y p)) ≠ (f x) ∧ (f (M0 G x y p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (M1 G x y p)) ≠ (f (M0 G x y p)) ∧ (f (M1 G x y p)) ≠ (f (p 1)) := g1.out hf
      have e2 : (f (M2 G x y p)) ≠ (f y) ∧ (f (M2 G x y p)) ≠ (f (p 3)) := g2.out hf
      have e3 : (f (M3 G x y p)) ≠ (f (M2 G x y p)) ∧ (f (M3 G x y p)) ≠ (f (p 4)) := g3.out hf
      have e4 : (f (M4 G x y p)) ≠ (f (M3 G x y p)) ∧ (f (M4 G x y p)) ≠ (f (p 5)) := g4.out hf
      simp only [hx, hy, hp 0, hp 1, hp 3, hp 4, hp 5] at e0 e1 e2 e3 e4 ⊢
      all_goals exact check (f (M0 G x y p)) e0 (f (M1 G x y p)) e1 (f (M2 G x y p)) e2 (f (M3 G x y p)) e3 (f (M4 G x y p)) e4
  have g6 : Gate G (M5 G x y p) (p 2) := by
    apply legal
    · obtain ⟨f,hf,hx,hy,hp⟩ := w (fun i : Fin 6 => match i.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 0)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (0 : C) ∧ z0 ≠ (1 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → ∀ z2 : C, z2 ≠ (1 : C) ∧ z2 ≠ (0 : C) → ∀ z3 : C, z3 ≠ z2 ∧ z3 ≠ (0 : C) → ∀ z4 : C, z4 ≠ z3 ∧ z4 ≠ (0 : C) → ∀ z5 : C, z5 ≠ z1 ∧ z5 ≠ z4 → z5 = (0 : C) := by decide +kernel
      have e0 : (f (M0 G x y p)) ≠ (f x) ∧ (f (M0 G x y p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (M1 G x y p)) ≠ (f (M0 G x y p)) ∧ (f (M1 G x y p)) ≠ (f (p 1)) := g1.out hf
      have e2 : (f (M2 G x y p)) ≠ (f y) ∧ (f (M2 G x y p)) ≠ (f (p 3)) := g2.out hf
      have e3 : (f (M3 G x y p)) ≠ (f (M2 G x y p)) ∧ (f (M3 G x y p)) ≠ (f (p 4)) := g3.out hf
      have e4 : (f (M4 G x y p)) ≠ (f (M3 G x y p)) ∧ (f (M4 G x y p)) ≠ (f (p 5)) := g4.out hf
      have e5 : (f (M5 G x y p)) ≠ (f (M1 G x y p)) ∧ (f (M5 G x y p)) ≠ (f (M4 G x y p)) := g5.out hf
      simp only [hx, hy, hp 0, hp 1, hp 2, hp 3, hp 4, hp 5] at e0 e1 e2 e3 e4 e5 ⊢
      all_goals exact check (f (M0 G x y p)) e0 (f (M1 G x y p)) e1 (f (M2 G x y p)) e2 (f (M3 G x y p)) e3 (f (M4 G x y p)) e4 (f (M5 G x y p)) e5
    · obtain ⟨f,hf,hx,hy,hp⟩ := w (fun i : Fin 6 => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 2)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (0 : C) ∧ z0 ≠ (0 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → ∀ z2 : C, z2 ≠ (1 : C) ∧ z2 ≠ (0 : C) → ∀ z3 : C, z3 ≠ z2 ∧ z3 ≠ (0 : C) → ∀ z4 : C, z4 ≠ z3 ∧ z4 ≠ (2 : C) → ∀ z5 : C, z5 ≠ z1 ∧ z5 ≠ z4 → z5 ≠ (0 : C) := by decide +kernel
      have e0 : (f (M0 G x y p)) ≠ (f x) ∧ (f (M0 G x y p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (M1 G x y p)) ≠ (f (M0 G x y p)) ∧ (f (M1 G x y p)) ≠ (f (p 1)) := g1.out hf
      have e2 : (f (M2 G x y p)) ≠ (f y) ∧ (f (M2 G x y p)) ≠ (f (p 3)) := g2.out hf
      have e3 : (f (M3 G x y p)) ≠ (f (M2 G x y p)) ∧ (f (M3 G x y p)) ≠ (f (p 4)) := g3.out hf
      have e4 : (f (M4 G x y p)) ≠ (f (M3 G x y p)) ∧ (f (M4 G x y p)) ≠ (f (p 5)) := g4.out hf
      have e5 : (f (M5 G x y p)) ≠ (f (M1 G x y p)) ∧ (f (M5 G x y p)) ≠ (f (M4 G x y p)) := g5.out hf
      simp only [hx, hy, hp 0, hp 1, hp 2, hp 3, hp 4, hp 5] at e0 e1 e2 e3 e4 e5 ⊢
      all_goals exact check (f (M0 G x y p)) e0 (f (M1 G x y p)) e1 (f (M2 G x y p)) e2 (f (M3 G x y p)) e3 (f (M4 G x y p)) e4 (f (M5 G x y p)) e5
  have g7 : Gate G (M6 G x y p) y := by
    apply legal
    · obtain ⟨f,hf,hx,hy,hp⟩ := w (fun i : Fin 6 => match i.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 2)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (0 : C) ∧ z0 ≠ (1 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → ∀ z2 : C, z2 ≠ (1 : C) ∧ z2 ≠ (0 : C) → ∀ z3 : C, z3 ≠ z2 ∧ z3 ≠ (0 : C) → ∀ z4 : C, z4 ≠ z3 ∧ z4 ≠ (2 : C) → ∀ z5 : C, z5 ≠ z1 ∧ z5 ≠ z4 → ∀ z6 : C, z6 ≠ z5 ∧ z6 ≠ (0 : C) → z6 = (1 : C) := by decide +kernel
      have e0 : (f (M0 G x y p)) ≠ (f x) ∧ (f (M0 G x y p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (M1 G x y p)) ≠ (f (M0 G x y p)) ∧ (f (M1 G x y p)) ≠ (f (p 1)) := g1.out hf
      have e2 : (f (M2 G x y p)) ≠ (f y) ∧ (f (M2 G x y p)) ≠ (f (p 3)) := g2.out hf
      have e3 : (f (M3 G x y p)) ≠ (f (M2 G x y p)) ∧ (f (M3 G x y p)) ≠ (f (p 4)) := g3.out hf
      have e4 : (f (M4 G x y p)) ≠ (f (M3 G x y p)) ∧ (f (M4 G x y p)) ≠ (f (p 5)) := g4.out hf
      have e5 : (f (M5 G x y p)) ≠ (f (M1 G x y p)) ∧ (f (M5 G x y p)) ≠ (f (M4 G x y p)) := g5.out hf
      have e6 : (f (M6 G x y p)) ≠ (f (M5 G x y p)) ∧ (f (M6 G x y p)) ≠ (f (p 2)) := g6.out hf
      simp only [hx, hy, hp 0, hp 1, hp 2, hp 3, hp 4, hp 5] at e0 e1 e2 e3 e4 e5 e6 ⊢
      all_goals exact check (f (M0 G x y p)) e0 (f (M1 G x y p)) e1 (f (M2 G x y p)) e2 (f (M3 G x y p)) e3 (f (M4 G x y p)) e4 (f (M5 G x y p)) e5 (f (M6 G x y p)) e6
    · obtain ⟨f,hf,hx,hy,hp⟩ := w (fun i : Fin 6 => match i.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 0 | _ => 0)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (0 : C) ∧ z0 ≠ (0 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → ∀ z2 : C, z2 ≠ (1 : C) ∧ z2 ≠ (0 : C) → ∀ z3 : C, z3 ≠ z2 ∧ z3 ≠ (0 : C) → ∀ z4 : C, z4 ≠ z3 ∧ z4 ≠ (0 : C) → ∀ z5 : C, z5 ≠ z1 ∧ z5 ≠ z4 → ∀ z6 : C, z6 ≠ z5 ∧ z6 ≠ (1 : C) → z6 ≠ (1 : C) := by decide +kernel
      have e0 : (f (M0 G x y p)) ≠ (f x) ∧ (f (M0 G x y p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (M1 G x y p)) ≠ (f (M0 G x y p)) ∧ (f (M1 G x y p)) ≠ (f (p 1)) := g1.out hf
      have e2 : (f (M2 G x y p)) ≠ (f y) ∧ (f (M2 G x y p)) ≠ (f (p 3)) := g2.out hf
      have e3 : (f (M3 G x y p)) ≠ (f (M2 G x y p)) ∧ (f (M3 G x y p)) ≠ (f (p 4)) := g3.out hf
      have e4 : (f (M4 G x y p)) ≠ (f (M3 G x y p)) ∧ (f (M4 G x y p)) ≠ (f (p 5)) := g4.out hf
      have e5 : (f (M5 G x y p)) ≠ (f (M1 G x y p)) ∧ (f (M5 G x y p)) ≠ (f (M4 G x y p)) := g5.out hf
      have e6 : (f (M6 G x y p)) ≠ (f (M5 G x y p)) ∧ (f (M6 G x y p)) ≠ (f (p 2)) := g6.out hf
      simp only [hx, hy, hp 0, hp 1, hp 2, hp 3, hp 4, hp 5] at e0 e1 e2 e3 e4 e5 e6 ⊢
      all_goals exact check (f (M0 G x y p)) e0 (f (M1 G x y p)) e1 (f (M2 G x y p)) e2 (f (M3 G x y p)) e3 (f (M4 G x y p)) e4 (f (M5 G x y p)) e5 (f (M6 G x y p)) e6
  have g8 : Gate G x (M5 G x y p) := by
    apply legal
    · obtain ⟨f,hf,hx,hy,hp⟩ := w (fun i : Fin 6 => match i.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 0)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (0 : C) ∧ z0 ≠ (1 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → ∀ z2 : C, z2 ≠ (1 : C) ∧ z2 ≠ (0 : C) → ∀ z3 : C, z3 ≠ z2 ∧ z3 ≠ (0 : C) → ∀ z4 : C, z4 ≠ z3 ∧ z4 ≠ (0 : C) → ∀ z5 : C, z5 ≠ z1 ∧ z5 ≠ z4 → ∀ z6 : C, z6 ≠ z5 ∧ z6 ≠ (0 : C) → ∀ z7 : C, z7 ≠ z6 ∧ z7 ≠ (1 : C) → (0 : C) = z5 := by decide +kernel
      have e0 : (f (M0 G x y p)) ≠ (f x) ∧ (f (M0 G x y p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (M1 G x y p)) ≠ (f (M0 G x y p)) ∧ (f (M1 G x y p)) ≠ (f (p 1)) := g1.out hf
      have e2 : (f (M2 G x y p)) ≠ (f y) ∧ (f (M2 G x y p)) ≠ (f (p 3)) := g2.out hf
      have e3 : (f (M3 G x y p)) ≠ (f (M2 G x y p)) ∧ (f (M3 G x y p)) ≠ (f (p 4)) := g3.out hf
      have e4 : (f (M4 G x y p)) ≠ (f (M3 G x y p)) ∧ (f (M4 G x y p)) ≠ (f (p 5)) := g4.out hf
      have e5 : (f (M5 G x y p)) ≠ (f (M1 G x y p)) ∧ (f (M5 G x y p)) ≠ (f (M4 G x y p)) := g5.out hf
      have e6 : (f (M6 G x y p)) ≠ (f (M5 G x y p)) ∧ (f (M6 G x y p)) ≠ (f (p 2)) := g6.out hf
      have e7 : (f (M7 G x y p)) ≠ (f (M6 G x y p)) ∧ (f (M7 G x y p)) ≠ (f y) := g7.out hf
      simp only [hx, hy, hp 0, hp 1, hp 2, hp 3, hp 4, hp 5] at e0 e1 e2 e3 e4 e5 e6 e7 ⊢
      all_goals exact check (f (M0 G x y p)) e0 (f (M1 G x y p)) e1 (f (M2 G x y p)) e2 (f (M3 G x y p)) e3 (f (M4 G x y p)) e4 (f (M5 G x y p)) e5 (f (M6 G x y p)) e6 (f (M7 G x y p)) e7
    · obtain ⟨f,hf,hx,hy,hp⟩ := w (fun i : Fin 6 => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 2)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (0 : C) ∧ z0 ≠ (0 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → ∀ z2 : C, z2 ≠ (1 : C) ∧ z2 ≠ (0 : C) → ∀ z3 : C, z3 ≠ z2 ∧ z3 ≠ (0 : C) → ∀ z4 : C, z4 ≠ z3 ∧ z4 ≠ (2 : C) → ∀ z5 : C, z5 ≠ z1 ∧ z5 ≠ z4 → ∀ z6 : C, z6 ≠ z5 ∧ z6 ≠ (0 : C) → ∀ z7 : C, z7 ≠ z6 ∧ z7 ≠ (1 : C) → (0 : C) ≠ z5 := by decide +kernel
      have e0 : (f (M0 G x y p)) ≠ (f x) ∧ (f (M0 G x y p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (M1 G x y p)) ≠ (f (M0 G x y p)) ∧ (f (M1 G x y p)) ≠ (f (p 1)) := g1.out hf
      have e2 : (f (M2 G x y p)) ≠ (f y) ∧ (f (M2 G x y p)) ≠ (f (p 3)) := g2.out hf
      have e3 : (f (M3 G x y p)) ≠ (f (M2 G x y p)) ∧ (f (M3 G x y p)) ≠ (f (p 4)) := g3.out hf
      have e4 : (f (M4 G x y p)) ≠ (f (M3 G x y p)) ∧ (f (M4 G x y p)) ≠ (f (p 5)) := g4.out hf
      have e5 : (f (M5 G x y p)) ≠ (f (M1 G x y p)) ∧ (f (M5 G x y p)) ≠ (f (M4 G x y p)) := g5.out hf
      have e6 : (f (M6 G x y p)) ≠ (f (M5 G x y p)) ∧ (f (M6 G x y p)) ≠ (f (p 2)) := g6.out hf
      have e7 : (f (M7 G x y p)) ≠ (f (M6 G x y p)) ∧ (f (M7 G x y p)) ≠ (f y) := g7.out hf
      simp only [hx, hy, hp 0, hp 1, hp 2, hp 3, hp 4, hp 5] at e0 e1 e2 e3 e4 e5 e6 e7 ⊢
      all_goals exact check (f (M0 G x y p)) e0 (f (M1 G x y p)) e1 (f (M2 G x y p)) e2 (f (M3 G x y p)) e3 (f (M4 G x y p)) e4 (f (M5 G x y p)) e5 (f (M6 G x y p)) e6 (f (M7 G x y p)) e7
  have g9 : Gate G (M7 G x y p) (M8 G x y p) := by
    apply legal
    · obtain ⟨f,hf,hx,hy,hp⟩ := w (fun i : Fin 6 => match i.val with | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 0 | _ => 0)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (0 : C) ∧ z0 ≠ (1 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (1 : C) → ∀ z2 : C, z2 ≠ (1 : C) ∧ z2 ≠ (0 : C) → ∀ z3 : C, z3 ≠ z2 ∧ z3 ≠ (0 : C) → ∀ z4 : C, z4 ≠ z3 ∧ z4 ≠ (0 : C) → ∀ z5 : C, z5 ≠ z1 ∧ z5 ≠ z4 → ∀ z6 : C, z6 ≠ z5 ∧ z6 ≠ (2 : C) → ∀ z7 : C, z7 ≠ z6 ∧ z7 ≠ (1 : C) → ∀ z8 : C, z8 ≠ (0 : C) ∧ z8 ≠ z5 → z7 = z8 := by decide +kernel
      have e0 : (f (M0 G x y p)) ≠ (f x) ∧ (f (M0 G x y p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (M1 G x y p)) ≠ (f (M0 G x y p)) ∧ (f (M1 G x y p)) ≠ (f (p 1)) := g1.out hf
      have e2 : (f (M2 G x y p)) ≠ (f y) ∧ (f (M2 G x y p)) ≠ (f (p 3)) := g2.out hf
      have e3 : (f (M3 G x y p)) ≠ (f (M2 G x y p)) ∧ (f (M3 G x y p)) ≠ (f (p 4)) := g3.out hf
      have e4 : (f (M4 G x y p)) ≠ (f (M3 G x y p)) ∧ (f (M4 G x y p)) ≠ (f (p 5)) := g4.out hf
      have e5 : (f (M5 G x y p)) ≠ (f (M1 G x y p)) ∧ (f (M5 G x y p)) ≠ (f (M4 G x y p)) := g5.out hf
      have e6 : (f (M6 G x y p)) ≠ (f (M5 G x y p)) ∧ (f (M6 G x y p)) ≠ (f (p 2)) := g6.out hf
      have e7 : (f (M7 G x y p)) ≠ (f (M6 G x y p)) ∧ (f (M7 G x y p)) ≠ (f y) := g7.out hf
      have e8 : (f (M8 G x y p)) ≠ (f x) ∧ (f (M8 G x y p)) ≠ (f (M5 G x y p)) := g8.out hf
      simp only [hx, hy, hp 0, hp 1, hp 2, hp 3, hp 4, hp 5] at e0 e1 e2 e3 e4 e5 e6 e7 e8 ⊢
      all_goals exact check (f (M0 G x y p)) e0 (f (M1 G x y p)) e1 (f (M2 G x y p)) e2 (f (M3 G x y p)) e3 (f (M4 G x y p)) e4 (f (M5 G x y p)) e5 (f (M6 G x y p)) e6 (f (M7 G x y p)) e7 (f (M8 G x y p)) e8
    · obtain ⟨f,hf,hx,hy,hp⟩ := w (fun i : Fin 6 => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 2)
      refine ⟨f,hf,?_⟩
      have check : ∀ z0 : C, z0 ≠ (0 : C) ∧ z0 ≠ (0 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → ∀ z2 : C, z2 ≠ (1 : C) ∧ z2 ≠ (0 : C) → ∀ z3 : C, z3 ≠ z2 ∧ z3 ≠ (0 : C) → ∀ z4 : C, z4 ≠ z3 ∧ z4 ≠ (2 : C) → ∀ z5 : C, z5 ≠ z1 ∧ z5 ≠ z4 → ∀ z6 : C, z6 ≠ z5 ∧ z6 ≠ (0 : C) → ∀ z7 : C, z7 ≠ z6 ∧ z7 ≠ (1 : C) → ∀ z8 : C, z8 ≠ (0 : C) ∧ z8 ≠ z5 → z7 ≠ z8 := by decide +kernel
      have e0 : (f (M0 G x y p)) ≠ (f x) ∧ (f (M0 G x y p)) ≠ (f (p 0)) := g0.out hf
      have e1 : (f (M1 G x y p)) ≠ (f (M0 G x y p)) ∧ (f (M1 G x y p)) ≠ (f (p 1)) := g1.out hf
      have e2 : (f (M2 G x y p)) ≠ (f y) ∧ (f (M2 G x y p)) ≠ (f (p 3)) := g2.out hf
      have e3 : (f (M3 G x y p)) ≠ (f (M2 G x y p)) ∧ (f (M3 G x y p)) ≠ (f (p 4)) := g3.out hf
      have e4 : (f (M4 G x y p)) ≠ (f (M3 G x y p)) ∧ (f (M4 G x y p)) ≠ (f (p 5)) := g4.out hf
      have e5 : (f (M5 G x y p)) ≠ (f (M1 G x y p)) ∧ (f (M5 G x y p)) ≠ (f (M4 G x y p)) := g5.out hf
      have e6 : (f (M6 G x y p)) ≠ (f (M5 G x y p)) ∧ (f (M6 G x y p)) ≠ (f (p 2)) := g6.out hf
      have e7 : (f (M7 G x y p)) ≠ (f (M6 G x y p)) ∧ (f (M7 G x y p)) ≠ (f y) := g7.out hf
      have e8 : (f (M8 G x y p)) ≠ (f x) ∧ (f (M8 G x y p)) ≠ (f (M5 G x y p)) := g8.out hf
      simp only [hx, hy, hp 0, hp 1, hp 2, hp 3, hp 4, hp 5] at e0 e1 e2 e3 e4 e5 e6 e7 e8 ⊢
      all_goals exact check (f (M0 G x y p)) e0 (f (M1 G x y p)) e1 (f (M2 G x y p)) e2 (f (M3 G x y p)) e3 (f (M4 G x y p)) e4 (f (M5 G x y p)) e5 (f (M6 G x y p)) e6 (f (M7 G x y p)) e7 (f (M8 G x y p)) e8
  exact ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9⟩
theorem goL {x y : V} {p : Fin 6 → V} {f : V → C} (ok : MOK G x y p) (hf : Proper G f) (hy : f y = 0)
    (hp : ∀ i, f (p i) = (fun i : Fin 6 => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 0 | _ => 2) i) : f (M9 G x y p) = f x := by
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9⟩ := ok
  have check : ∀ v : C, ∀ z0 : C, z0 ≠ v ∧ z0 ≠ (0 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (0 : C) → ∀ z2 : C, z2 ≠ (0 : C) ∧ z2 ≠ (1 : C) → ∀ z3 : C, z3 ≠ z2 ∧ z3 ≠ (0 : C) → ∀ z4 : C, z4 ≠ z3 ∧ z4 ≠ (2 : C) → ∀ z5 : C, z5 ≠ z1 ∧ z5 ≠ z4 → ∀ z6 : C, z6 ≠ z5 ∧ z6 ≠ (0 : C) → ∀ z7 : C, z7 ≠ z6 ∧ z7 ≠ (0 : C) → ∀ z8 : C, z8 ≠ v ∧ z8 ≠ z5 → ∀ z9 : C, z9 ≠ z7 ∧ z9 ≠ z8 → z9 = v := by decide +kernel
  have e0 : (f (M0 G x y p)) ≠ (f x) ∧ (f (M0 G x y p)) ≠ (f (p 0)) := g0.out hf
  have e1 : (f (M1 G x y p)) ≠ (f (M0 G x y p)) ∧ (f (M1 G x y p)) ≠ (f (p 1)) := g1.out hf
  have e2 : (f (M2 G x y p)) ≠ (f y) ∧ (f (M2 G x y p)) ≠ (f (p 3)) := g2.out hf
  have e3 : (f (M3 G x y p)) ≠ (f (M2 G x y p)) ∧ (f (M3 G x y p)) ≠ (f (p 4)) := g3.out hf
  have e4 : (f (M4 G x y p)) ≠ (f (M3 G x y p)) ∧ (f (M4 G x y p)) ≠ (f (p 5)) := g4.out hf
  have e5 : (f (M5 G x y p)) ≠ (f (M1 G x y p)) ∧ (f (M5 G x y p)) ≠ (f (M4 G x y p)) := g5.out hf
  have e6 : (f (M6 G x y p)) ≠ (f (M5 G x y p)) ∧ (f (M6 G x y p)) ≠ (f (p 2)) := g6.out hf
  have e7 : (f (M7 G x y p)) ≠ (f (M6 G x y p)) ∧ (f (M7 G x y p)) ≠ (f y) := g7.out hf
  have e8 : (f (M8 G x y p)) ≠ (f x) ∧ (f (M8 G x y p)) ≠ (f (M5 G x y p)) := g8.out hf
  have e9 : (f (M9 G x y p)) ≠ (f (M7 G x y p)) ∧ (f (M9 G x y p)) ≠ (f (M8 G x y p)) := g9.out hf
  simp only [hy, hp 0, hp 1, hp 2, hp 3, hp 4, hp 5] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 ⊢
  all_goals exact check (f x) (f (M0 G x y p)) e0 (f (M1 G x y p)) e1 (f (M2 G x y p)) e2 (f (M3 G x y p)) e3 (f (M4 G x y p)) e4 (f (M5 G x y p)) e5 (f (M6 G x y p)) e6 (f (M7 G x y p)) e7 (f (M8 G x y p)) e8 (f (M9 G x y p)) e9
theorem goR {x y : V} {p : Fin 6 → V} {f : V → C} (ok : MOK G x y p) (hf : Proper G f) (hx : f x = 0)
    (hp : ∀ i, f (p i) = (fun i : Fin 6 => match i.val with | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 0) i) : f (M9 G x y p) = f y := by
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9⟩ := ok
  have check : ∀ v : C, ∀ z0 : C, z0 ≠ (0 : C) ∧ z0 ≠ (1 : C) → ∀ z1 : C, z1 ≠ z0 ∧ z1 ≠ (1 : C) → ∀ z2 : C, z2 ≠ v ∧ z2 ≠ (0 : C) → ∀ z3 : C, z3 ≠ z2 ∧ z3 ≠ (0 : C) → ∀ z4 : C, z4 ≠ z3 ∧ z4 ≠ (0 : C) → ∀ z5 : C, z5 ≠ z1 ∧ z5 ≠ z4 → ∀ z6 : C, z6 ≠ z5 ∧ z6 ≠ (0 : C) → ∀ z7 : C, z7 ≠ z6 ∧ z7 ≠ v → ∀ z8 : C, z8 ≠ (0 : C) ∧ z8 ≠ z5 → ∀ z9 : C, z9 ≠ z7 ∧ z9 ≠ z8 → z9 = v := by decide +kernel
  have e0 : (f (M0 G x y p)) ≠ (f x) ∧ (f (M0 G x y p)) ≠ (f (p 0)) := g0.out hf
  have e1 : (f (M1 G x y p)) ≠ (f (M0 G x y p)) ∧ (f (M1 G x y p)) ≠ (f (p 1)) := g1.out hf
  have e2 : (f (M2 G x y p)) ≠ (f y) ∧ (f (M2 G x y p)) ≠ (f (p 3)) := g2.out hf
  have e3 : (f (M3 G x y p)) ≠ (f (M2 G x y p)) ∧ (f (M3 G x y p)) ≠ (f (p 4)) := g3.out hf
  have e4 : (f (M4 G x y p)) ≠ (f (M3 G x y p)) ∧ (f (M4 G x y p)) ≠ (f (p 5)) := g4.out hf
  have e5 : (f (M5 G x y p)) ≠ (f (M1 G x y p)) ∧ (f (M5 G x y p)) ≠ (f (M4 G x y p)) := g5.out hf
  have e6 : (f (M6 G x y p)) ≠ (f (M5 G x y p)) ∧ (f (M6 G x y p)) ≠ (f (p 2)) := g6.out hf
  have e7 : (f (M7 G x y p)) ≠ (f (M6 G x y p)) ∧ (f (M7 G x y p)) ≠ (f y) := g7.out hf
  have e8 : (f (M8 G x y p)) ≠ (f x) ∧ (f (M8 G x y p)) ≠ (f (M5 G x y p)) := g8.out hf
  have e9 : (f (M9 G x y p)) ≠ (f (M7 G x y p)) ∧ (f (M9 G x y p)) ≠ (f (M8 G x y p)) := g9.out hf
  simp only [hx, hp 0, hp 1, hp 2, hp 3, hp 4, hp 5] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 ⊢
  all_goals exact check (f y) (f (M0 G x y p)) e0 (f (M1 G x y p)) e1 (f (M2 G x y p)) e2 (f (M3 G x y p)) e3 (f (M4 G x y p)) e4 (f (M5 G x y p)) e5 (f (M6 G x y p)) e6 (f (M7 G x y p)) e7 (f (M8 G x y p)) e8 (f (M9 G x y p)) e9

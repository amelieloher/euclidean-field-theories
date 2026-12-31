module

public import YMFlow.M1.Proofs.Fluctuation.Setup
public import YMFlow.Lib.Misc.Misc11

/-!
# Completing the square: `Kern.gamma`, `stepInf`, `Kern.jmap`, `Kern.prime` (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

namespace Setup

variable {p : BlockParams} {K : Kern} (D : Setup p K)

theorem ofF_coe (x : Lib.Misc.LL) (h : Memℓ2 ⇑x) : Lib.Misc.ofF ⇑x h = x := rfl

theorem complete_sq (a G : Lib.Misc.LL) (ha : IsFree p a) :
    inner ℝ a (D.Mop a) - 2 * inner ℝ G a =
      inner ℝ (a - D.Γop G) (D.Mop (a - D.Γop G)) - inner ℝ G (D.Γop G) := by
  set h := D.Γop G
  have h1 : inner ℝ a (D.Mop h) = inner ℝ a G := D.inner_MΓ a G ha
  have h2 : inner ℝ h (D.Mop a) = inner ℝ a G := by
    rw [← D.Mop_symm h a, real_inner_comm a (D.Mop h), h1]
  have h3 : inner ℝ h (D.Mop h) = inner ℝ G h := by
    rw [D.inner_MΓ h G (D.Γop_free G), real_inner_comm h G]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3, real_inner_comm a G]
  ring

theorem energyM (A : Field ℤ ℝ) (hA : Memℓ2 A) :
    K.pair A A + l2sq (p.Tb A) = inner ℝ (Lib.Misc.ofF A hA) (D.Mop (Lib.Misc.ofF A hA)) := by
  rw [D.pair_eq A hA, D.Tb_eq A hA, l2sq_eq _ (Lib.Misc.memℓ2_coe _), ofF_coe, D.inner_Mop]

theorem bddAbove_of {ι : Type} [Nonempty ι] {f : ι → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) :
    BddAbove (Set.range f) := ⟨c, by rintro _ ⟨i, rfl⟩; exact h i⟩

theorem bddBelow_of {ι : Type} [Nonempty ι] {f : ι → ℝ} {c : ℝ} (h : ∀ i, c ≤ f i) :
    BddBelow (Set.range f) := ⟨c, by rintro _ ⟨i, rfl⟩; exact h i⟩

instance nonempty_free (p : BlockParams) : Nonempty {A : Field ℤ ℝ // FreeL2 p.b A} :=
  ⟨⟨0, by simp [FreeL2, Memℓ2]⟩⟩

/-- The Legendre supremum is `⟨g, Γg⟩`. -/
theorem gs_eq (x : Lib.Misc.LL) : gammaSup p K ⇑x = inner ℝ x (D.Γop x) := by
  unfold gammaSup
  have hval : ∀ A : {A : Field ℤ ℝ // FreeL2 p.b A},
      2 * l2inner (⇑x) A.1 - (K.pair A.1 A.1 + l2sq (p.Tb A.1)) =
        inner ℝ x (D.Γop x) - inner ℝ (Lib.Misc.ofF A.1 A.2.1 - D.Γop x)
          (D.Mop (Lib.Misc.ofF A.1 A.2.1 - D.Γop x)) := fun A => by
    have h := D.complete_sq (Lib.Misc.ofF A.1 A.2.1) x A.2.2
    rw [D.energyM A.1 A.2.1, Lib.Misc.l2inner_eq _ _ (Lib.Misc.memℓ2_coe x) A.2.1, ofF_coe]
    linarith
  have hle : ∀ A : {A : Field ℤ ℝ // FreeL2 p.b A},
      2 * l2inner (⇑x) A.1 - (K.pair A.1 A.1 + l2sq (p.Tb A.1)) ≤ inner ℝ x (D.Γop x) := fun A => by
    rw [hval A]
    have := D.inner_Mop_nonneg (Lib.Misc.ofF A.1 A.2.1 - D.Γop x) fun e he => by
      rw [lp.coeFn_sub, Pi.sub_apply, Lib.Misc.ofF_apply, A.2.2 e he, D.Γop_tree x e he, sub_zero]
    linarith
  refine le_antisymm (ciSup_le hle) (le_ciSup_of_le (bddAbove_of hle)
    ⟨⇑(D.Γop x), Lib.Misc.memℓ2_coe _, D.Γop_tree x⟩ (le_of_eq ?_))
  rw [hval]
  simp [ofF_coe]

/-- `Kern.gamma = Γ`. -/
theorem gamma_eq : K.gamma p = D.Γ := by
  funext e e'
  unfold Kern.gamma
  split_ifs with h
  · exact (D.Γtree e e' h).symm
  · have hu : ∀ f : Link ℤ, unitField f = ⇑(lp.single 2 f (1 : ℝ) : Lib.Misc.LL) := fun f => rfl
    have hsum : unitField e + unitField e' = ⇑(lp.single 2 e (1 : ℝ) + lp.single 2 e' 1 : Lib.Misc.LL) := by
      rw [lp.coeFn_add]; rfl
    rw [hsum, hu, hu, gs_eq, gs_eq, gs_eq]
    have hs : ∀ f g : Link ℤ, inner ℝ (lp.single 2 f (1 : ℝ) : Lib.Misc.LL)
        (D.Γop (lp.single 2 g 1)) = D.Γ f g := fun f g => by
      classical
      rw [lp.inner_single_left, Γop, kop_single]; simp
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hs, hs, hs, hs, D.Γsymm e' e]
    ring

/-- The quadratic form of `K'`. -/
def Q (b : Lib.Misc.LL) : ℝ := ‖b‖ ^ 2 - inner ℝ (D.Tad b) (D.Γop (D.Tad b))

/-- (e.square) in `ℓ²`. -/
theorem energy_eq (A B : Field ℤ ℝ) (hA : Memℓ2 A) (hB : Memℓ2 B) (hfree : IsFree p (Lib.Misc.ofF A hA)) :
    2 * stepEnergy p K B A =
      inner ℝ (Lib.Misc.ofF A hA - D.Γop (D.Tad (Lib.Misc.ofF B hB))) (D.Mop (Lib.Misc.ofF A hA - D.Γop (D.Tad (Lib.Misc.ofF B hB)))) +
        D.Q (Lib.Misc.ofF B hB) := by
  set a := Lib.Misc.ofF A hA
  set b := Lib.Misc.ofF B hB
  have h1 : B - p.Tb A = ⇑(b - D.Top a) := by
    rw [D.Tb_eq A hA, lp.coeFn_sub]; rfl
  have h2 : l2sq (B - p.Tb A) = ‖b‖ ^ 2 - 2 * inner ℝ (D.Tad b) a + ‖D.Top a‖ ^ 2 := by
    rw [h1, l2sq_eq _ (Lib.Misc.memℓ2_coe _), ofF_coe, norm_sub_sq_real, real_inner_comm (D.Top a) b, D.Top_adj,
      real_inner_comm (D.Tad b) a]
  have h3 := D.complete_sq a (D.Tad b) hfree
  unfold stepEnergy Q
  rw [h2, D.pair_eq A hA]
  rw [D.inner_Mop] at h3
  linarith

/-- The minimiser. -/
def jB (B : Field ℤ ℝ) (hB : Memℓ2 B) : Lib.Misc.LL := D.Γop (D.Tad (Lib.Misc.ofF B hB))

theorem jB_free (B : Field ℤ ℝ) (hB : Memℓ2 B) : IsFree p (D.jB B hB) := D.Γop_free _

/-- `stepInf = ½ Q`, attained exactly at `jB`. -/
theorem stepInf_eq (B : Field ℤ ℝ) (hB : Memℓ2 B) : stepInf p K B = D.Q (Lib.Misc.ofF B hB) / 2 := by
  unfold stepInf
  have hge : ∀ A : {A : Field ℤ ℝ // FreeL2 p.b A}, D.Q (Lib.Misc.ofF B hB) / 2 ≤ stepEnergy p K B A.1 :=
    fun A => by
      have h := D.energy_eq A.1 B A.2.1 hB A.2.2
      have := D.inner_Mop_nonneg (Lib.Misc.ofF A.1 A.2.1 - D.jB B hB) fun e he => by
        rw [lp.coeFn_sub, Pi.sub_apply, Lib.Misc.ofF_apply, A.2.2 e he, D.jB_free B hB e he, sub_zero]
      unfold jB at this
      linarith
  refine le_antisymm (ciInf_le_of_le (bddBelow_of hge) ⟨⇑(D.jB B hB), Lib.Misc.memℓ2_coe _, D.jB_free B hB⟩
    (le_of_eq ?_)) (le_ciInf hge)
  have h := D.energy_eq (⇑(D.jB B hB)) B (Lib.Misc.memℓ2_coe _) hB (D.jB_free B hB)
  simp only [ofF_coe, jB, sub_self, map_zero, inner_zero_left, zero_add] at h
  have h' : stepEnergy p K B ⇑(D.jB B hB) = D.Q (Lib.Misc.ofF B hB) / 2 := by unfold jB; linarith
  exact h'

theorem stepEnergy_jB (B : Field ℤ ℝ) (hB : Memℓ2 B) :
    stepEnergy p K B ⇑(D.jB B hB) = stepInf p K B := by
  have h := D.energy_eq (⇑(D.jB B hB)) B (Lib.Misc.memℓ2_coe _) hB (D.jB_free B hB)
  simp only [ofF_coe, jB, sub_self, map_zero, inner_zero_left, zero_add] at h
  rw [D.stepInf_eq B hB]; unfold jB; linarith

theorem stepEnergy_unique (A B : Field ℤ ℝ) (hA : FreeL2 p.b A) (hB : Memℓ2 B)
    (h : stepEnergy p K B A = stepInf p K B) : A = ⇑(D.jB B hB) := by
  have h1 := D.energy_eq A B hA.1 hB hA.2
  rw [h, D.stepInf_eq B hB] at h1
  have h2 : inner ℝ (Lib.Misc.ofF A hA.1 - D.jB B hB) (D.Mop (Lib.Misc.ofF A hA.1 - D.jB B hB)) = 0 := by
    unfold jB; linarith
  have h3 := D.coerLL (Lib.Misc.ofF A hA.1 - D.jB B hB) fun e he => by
    rw [lp.coeFn_sub, Pi.sub_apply, Lib.Misc.ofF_apply, hA.2 e he, D.jB_free B hB e he, sub_zero]
  rw [h2] at h3
  have h4 : ‖Lib.Misc.ofF A hA.1 - D.jB B hB‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith) D.hc) (sq_nonneg _)
  have h5 : Lib.Misc.ofF A hA.1 - D.jB B hB = 0 := by
    rw [sq_eq_zero_iff, norm_eq_zero] at h4; exact h4
  have h6 : Lib.Misc.ofF A hA.1 = D.jB B hB := sub_eq_zero.1 h5
  rw [← h6]; rfl

end Setup

end YMFlow.M1.Fluctuation

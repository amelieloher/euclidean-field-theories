module

public import SigmaModel.Proofs.Step.WindowRetained.OrdinaryExponentTail
public import SigmaModel.Proofs.Step.WindowRetained.TrimmedFactorProduct
public import SigmaModel.Proofs.Step.WindowRetained.MaskedPath
public import SigmaModel.Proofs.Step.WindowRetained.ExponentPower

/-! Polynomial derivatives of the masked first and repeated powers on the
whole Gaussian space, LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LiftFlatScore

/-- Physical readout locality for the finite ordinary factor. -/
structure RetainedReadGeometry {n : ℕ} (X : StepOn ℝ n Lattice Lattice) (r : ℕ)
    (δ κ : ℝ) : Prop where
  grid : ∃ A : ℕ → ℝ, X.g.IsRegular A
  plane : X.T = Periods.plane
  coarse : X.T.IsCoarse X.g X.T'
  avg : X.O.avg = X.g.avg
  scale : 2 * (cutRange X.M : ℝ) + X.g.side + 1 ≤ X.M
  radius : 0 < X.S.rStar
  threshold : 0 < X.u
  mask : X.S.rStar * Real.log (2 / X.u) + 1 ≤ X.M
  sym : X.sym = Finset.univ ∨ X.sym = turnCodes
  smooth : X.F.IsRegular X.T r X.M X.u 32 δ
  cover : X.K.IsRegular X.T X.M X.u 32 κ

/-- Both powers inherit polynomial derivatives even outside the calm set:
a large attachment coordinate makes the factor identically zero near the test. -/
theorem ordinary_factor_tail (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      (X : StepOn ℝ n Lattice Lattice) (B : Finset Lattice)
      (V : D → Config Lattice n) (a : D) (Z : X.free B ∅ × Fin n → ℝ)
      (T t : ℝ) (k : TermKind) (o : Lattice) (R : Finset Lattice)
      (r : ℕ) (δ κ : ℝ),
      RetainedReadGeometry X r δ κ → PhysicalTermScale X B T → CutoffPathScale X T t →
      C ≤ T → ‖Z‖ ≤ T →
      (∀ y ∈ B, LiftFlatScore.JetAt 8 (fun z => (V z y : Amb n)) a T) →
      X.supp (.term k o R 0) ⊆ B →
      (k.order = 2 ∨ (k.order = 4 ∧ k ≠ .smooth)) →
      LiftFlatScore.JetAt 8 (fun z => X.factor (X.calmState B (V z) Z) (.term k o R 0))
        a (T^280000 * termCharge X k o R) ∧
      LiftFlatScore.JetAt 8 (fun z => X.factor (X.calmState B (V z) Z) (.term k o R 1))
        a (T^280000 * termCharge X k o R ^ 2) := by
  obtain ⟨Cf,hCf,hfield⟩ := field_power
  obtain ⟨Ct,hCt,htrim⟩ := trimmed_field_power n
  obtain ⟨Ce,hCe,hexp⟩ := ordinary_exponent_tail n
  obtain ⟨Cm,hCm,hmask⟩ := masked_exponent_path_budget n
  let C := max (max Cf Ct) (max Ce Cm)
  refine ⟨C,hCf.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro D _ _ X B V a Z T t k o R r δ κ hg hs hcut hCT hZ hV hS hk
  obtain ⟨Ag,hAg⟩ := hg.grid
  let P := @insert Lattice (Finset Lattice) (@Finset.instInsert Lattice
    (Classical.decEq Lattice)) o R
  let w := termCharge X k o R
  let f := fun z => X.expo ⟨B,∅,V z,trimmedSample X B P (V z) Z⟩ k o R
  have hT : 1 ≤ T := by linarith [hs.large]
  have hw : 0 ≤ w := termCharge_nonneg X k o R
  have hR : R ⊆ B := (term_blocks_subset X k o R 0).trans hS
  have hsym : (false,false,false) ∈ X.sym := by
    rcases hg.sym with h | h
    · rw [h]; exact Finset.mem_univ _
    · rw [h]; decide
  have H := hfield X B hAg hg.coarse V a Z T hs.toFinitePathScale
    ((le_max_left _ _).trans ((le_max_left _ _).trans hCT)) hZ hV
  have hangle : AnglePathBudget X B P V Z a (T^74) := by
    refine ⟨fun x _ => (H.parent x (Finset.mem_filter.mp x.2).1).mono
      (le_self_pow₀ hT (by decide)),fun x _ => H.coord x⟩
  have hsmall (h : ∀ x : X.free B ∅,
      X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 P →
      ‖sampleCoord X B (V a) Z x‖ ≤ 1/3) :
      LiftFlatScore.JetAt 8 f a (T^100000*w) := by
    have F := htrim X B P hAg hg.coarse V a Z T hs.toFinitePathScale
      ((le_max_right _ _).trans ((le_max_left _ _).trans hCT)) H hV h
    exact hexp X B P V a Z T t k o R hg.plane hAg.lawful hg.coarse hsym
      ((le_max_left _ _).trans ((le_max_right _ _).trans hCT)) hR hs hcut H F hk
  have Hm := hmask X B P V Z a (T^74) t (T^100000*w) (one_le_pow₀ hT)
    hcut.pos hcut.one (by positivity) hcut.chart_pos hcut.chart_cap hcut.attachment hangle f hsmall
  let A := ((1+((X.free B ∅).card:ℝ))*(Cm*t⁻¹^8*(T^74)^128))^8
  have hA : A ≤ T^75864 := attachment_budget_power hs.large hCm
    ((le_max_right _ _).trans ((le_max_right _ _).trans hCT)) hcut.pos hcut.inv
    (by positivity) hs.free_card
  have hS' : X.supp (.term k o R 1) ⊆ B := hS
  have hE (j : Fin 3) (hj : j = 0 ∨ j = 1) (z : D) :
      X.factor (X.calmState B (V z) Z) (.term k o R j) =
        X.att (X.calmState B (V z) Z) P * StepOn.powerPart j (f z) := by
    have hSj : X.supp (.term k o R j) ⊆ B := by rcases hj with rfl | rfl <;> assumption
    rw [← trimmed_factor_eq X B hAg.lawful hg.coarse hg.avg hg.scale hg.radius
      hg.threshold hg.mask hg.sym hg.smooth hg.cover k o R j hSj (V z) Z]
    exact trimmed_factor_product X B (V z) Z k o R j
  have h₁ : (fun z => X.factor (X.calmState B (V z) Z) (.term k o R 0)) =
      fun z => X.att (X.calmState B (V z) Z) P * f z := by
    funext z
    simp [hE 0 (Or.inl rfl) z,StepOn.powerPart]
  have h₂ : (fun z => X.factor (X.calmState B (V z) Z) (.term k o R 1)) =
      fun z => X.att (X.calmState B (V z) Z) P * f z^2/2 := by
    funext z
    simp [hE 1 (Or.inr rfl) z,StepOn.powerPart]
    ring
  have hA₀ : 0 ≤ A := by
    dsimp only [A]
    exact Even.pow_nonneg (by decide : Even (8:ℕ)) _
  have hTw : 0 ≤ T^100000*w := mul_nonneg (pow_nonneg (zero_le_one.trans hT) _) hw
  rw [h₁,h₂]
  refine ⟨Hm.1.mono ?_,Hm.2.mono ?_⟩
  · change 2^8*A*(T^100000*w) ≤ T^280000*w
    calc
      _ ≤ T*T^75864*(T^100000*w) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [hs.large]) hA
          hA₀ (zero_le_one.trans hT)) hTw
      _ = T^175865*w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT (by decide)) hw
  · change 2^16*A*(T^100000*w)^2/2 ≤ T^280000*w^2
    calc
      _ ≤ T*T^75864*(T^100000*w)^2 := by
        calc
          _ ≤ 2^16*A*(T^100000*w)^2 := div_le_self
            (mul_nonneg (mul_nonneg (by norm_num) hA₀) (sq_nonneg _))
            (by norm_num)
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul (by have hh := hs.large; norm_num at hh ⊢; linarith) hA
              hA₀ (zero_le_one.trans hT)) (sq_nonneg _)
      _ = T^275865*w^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT (by decide)) (sq_nonneg w)

end SigmaModel.WindowRetained

module

public import SigmaModel.Proofs.Step.FormalContraction.Scaling
public import SigmaModel.Proofs.Step.FormalContraction.FamilyBounds
public import SigmaModel.Proofs.Step.FormalContraction.KernelBounds

/-!
# Fixed exponential rates for bounded coefficient boxes
L1962, L1986 and L6851. The degree-two dependence on the old coefficients
makes it possible to keep the rates when enlarging the coefficient bound.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical

theorem polyWeight_mono {a b : ℝ} (hab : a ≤ b) (r : Site 0 0) :
    polyWeight a r ≤ polyWeight b r := by
  unfold polyWeight
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))) (by positivity)

theorem pairWeight_mono {a b : ℝ} (hab : a ≤ b) {h : ℕ}
    (r : Fin h → Site 0 0 × Site 0 0) : pairWeight a r ≤ pairWeight b r := by
  have hw (σ : ℝ) (x : Site 0 0) : 0 ≤ polyWeight σ x := by unfold polyWeight; positivity
  unfold pairWeight
  apply add_le_add
  · apply Finset.prod_le_prod₀
    · exact fun i _ => mul_nonneg (hw _ _) (hw _ _)
    · exact fun i _ => mul_le_mul (polyWeight_mono hab _) (polyWeight_mono hab _) (hw _ _) (hw _ _)
  · split_ifs
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hw _ _) (polyWeight_mono hab _) 2)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · rfl

theorem bound_rate_mono {a b N : ℝ} {h : ℕ}
    {f : (Fin h → Site 0 0 × Site 0 0) → ℝ}
    (hf : FamilyLe b N f) (hab : a ≤ b) : FamilyLe a N f := by
  intro S
  exact (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
    (pairWeight_mono hab r) (abs_nonneg _)).trans (hf S)

theorem bound_smul {σ N : ℝ} {h : ℕ}
    {f : (Fin h → Site 0 0 × Site 0 0) → ℝ} (hf : FamilyLe σ N f) (a : ℝ) :
    FamilyLe σ (|a| * N) (a • f) := by
  intro S
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hf S) (abs_nonneg _)

theorem box_smul {σ N : ℕ × ℕ → ℝ} {a : PolyCoef} (ha : InBox σ N a) (t : ℝ) :
    InBox σ (fun p => |t| * N p) (t • a) := fun p hp => bound_smul (ha p hp) t

theorem box_zero (σ : ℕ × ℕ → ℝ) : InBox σ (fun _ => 0) 0 :=
  fun p _ => bound_zero (σ p) p.2

theorem box_mono {σ N M : ℕ × ℕ → ℝ} {a : PolyCoef} (ha : InBox σ N a)
    (h : ∀ p ∈ polyOrders, N p ≤ M p) : InBox σ M a :=
  fun p hp => bound_mono (ha p hp) (h p hp)

theorem norm_interpolate {ω : Leg Lattice Lattice → ℝ} {F G H : Gram Lattice Lattice}
    {N : ℝ} (hF : F.NormLe ω N) (hG : G.NormLe ω N) (hH : H.NormLe ω N) (t : ℝ) :
    (interpolate t F G H).NormLe ω
      ((|interp0 t| + |interp1 t| + |interpNeg t|) * N) := by
  unfold interpolate
  exact norm_mono (norm_add (norm_add (norm_smul hF _) (norm_smul hG _)) (norm_smul hH _))
    (le_of_eq (by ring))

theorem interpolate_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℝ) (F G H F' G' H' : E) :
    interpolate t F G H - interpolate t F' G' H' =
      interpolate t (F-F') (G-G') (H-H') := by
  unfold interpolate
  module

/-- The four series used in formalStep, at the origin zero. -/
structure StepSeriesBounds (I : FormalInput Lattice Lattice)
    (ω : Leg Lattice Lattice → ℝ) (N : ℝ) : Prop where
  second : (I.second 0).NormLe ω N
  fourth : (I.fourth 0).NormLe ω N
  energy₂ : (I.energyCoef 2).NormLe ω N
  energy₄ : (I.energyCoef 4).NormLe ω N

structure StepSeriesDifference (I J : FormalInput Lattice Lattice)
    (ω : Leg Lattice Lattice → ℝ) (N : ℝ) : Prop where
  second : (I.second 0 - J.second 0).NormLe ω N
  fourth : (I.fourth 0 - J.fourth 0).NormLe ω N
  energy₂ : (I.energyCoef 2 - J.energyCoef 2).NormLe ω N
  energy₄ : (I.energyCoef 4 - J.energyCoef 4).NormLe ω N

private theorem poly_scale_box {σ : ℕ × ℕ → ℝ} {U T : ℝ} {a : PolyCoef}
    (ha : InBox σ (fun _ => U) a) (hU : 0 < U) (hT : U ≤ T) :
    InBox σ (fun _ => 1) (T⁻¹ • a) := by
  have hT' := hU.trans_le hT
  apply box_mono (box_smul ha T⁻¹)
  intro p _
  rw [abs_of_nonneg (inv_nonneg.mpr hT'.le)]
  exact (mul_le_mul_of_nonneg_left hT (inv_nonneg.mpr hT'.le)).trans_eq
    (inv_mul_cancel₀ hT'.ne')

private theorem poly_scale_diff {σ : ℕ × ℕ → ℝ} {t T : ℝ} {a b : PolyCoef}
    (hab : InBox σ (fun _ => t) (a-b)) (ht : 0 ≤ t) (hT : 1 ≤ T) :
    InBox σ (fun _ => t) (T⁻¹ • a - T⁻¹ • b) := by
  rw [← smul_sub]
  apply box_mono (box_smul hab T⁻¹)
  intro p _
  rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hT))]
  exact mul_le_of_le_one_left ht (inv_le_one_of_one_le₀ hT)

/-- The rate is chosen once, and the constant then depends on the size of the coefficient box. -/
theorem enlarged_series_bounds (hBounds : FormalBounds.Stmt) (n ℓ : ℕ)
    (c₀ c B : ℝ) (τ : ℕ × ℕ → ℝ) (hc : 0 < c) (hB : 1 ≤ B)
    (hτ : ∀ p, 0 < τ p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ U : ℝ, 0 < U → ∃ K : ℝ, 0 < K ∧
      ∀ (g : StepGrid) (sym : Finset (Bool × Bool × Bool)),
        g.IsLawful → g.side = ℓ → sym.Nonempty →
        ∀ (O : StepOps Lattice Lattice) (a : PolyCoef),
          O.SmallOn g Periods.plane Periods.plane c B →
          InBox τ (fun _ => U) a →
        let F := fun O a => (⟨n,g,Periods.plane,Periods.plane,O,c₀,sym,a⟩ :
          FormalInput Lattice Lattice)
        let ω := anchorWeight g Periods.plane Periods.plane ρ 0
        StepSeriesBounds (F O a) ω K ∧
          ∀ (O' : StepOps Lattice Lattice) (a' : PolyCoef) (t : ℝ),
            0 ≤ t → O'.SmallOn g Periods.plane Periods.plane c B →
            InBox τ (fun _ => U) a' →
            (O.sub O').SmallOn g Periods.plane Periods.plane c t →
            InBox τ (fun _ => t) (a-a') →
            StepSeriesDifference (F O a) (F O' a') ω (K*t) := by
  obtain ⟨ρ,Kb,hρ,hKb,h⟩ := hBounds n ℓ c₀ c B τ hc hτ
  refine ⟨ρ,hρ,?_⟩
  intro U hU
  let T := max 1 U
  have hT : 1 ≤ T := le_max_left _ _
  have hT' : 0 < T := zero_lt_one.trans_le hT
  let A := |interp0 T| + |interp1 T| + |interpNeg T|
  let K := (1+A)*Kb
  have hA : 0 ≤ A := by unfold A; positivity
  have hK : 0 < K := by unfold K; positivity
  have hKK : Kb ≤ K := by
    unfold K
    exact le_mul_of_one_le_left hKb.le (by linarith)
  have hKA : A*Kb ≤ K := by
    unfold K
    exact mul_le_mul_of_nonneg_right (by linarith) hKb.le
  refine ⟨K,hK,?_⟩
  intro g sym hg hℓ hs O a hO ha
  let F := fun O a => (⟨n,g,Periods.plane,Periods.plane,O,c₀,sym,a⟩ :
    FormalInput Lattice Lattice)
  let ω := anchorWeight g Periods.plane Periods.plane ρ 0
  have hGet (O : StepOps Lattice Lattice) (a : PolyCoef)
      (hO : O.SmallOn g Periods.plane Periods.plane c B) (ha : InBox τ (fun _ => B) a) :
      (F O a).HasPairSums ∧ StepSeriesBounds (F O a) ω Kb ∧
        ∀ (O' : StepOps Lattice Lattice) (a' : PolyCoef) (t : ℝ), 0 ≤ t →
          O'.SmallOn g Periods.plane Periods.plane c B → InBox τ (fun _ => B) a' →
          (O.sub O').SmallOn g Periods.plane Periods.plane c t →
          InBox τ (fun _ => t) (a-a') → StepSeriesDifference (F O a) (F O' a') ω (Kb*t) := by
    obtain ⟨hPair,hOrigin,hDiff⟩ := h g sym hg hℓ hs Lattice Lattice
      Periods.plane Periods.plane (plane_coarse g) O a hO ha
    have hO₀ := hOrigin 0
    refine ⟨hPair,⟨hO₀.2.2.1,hO₀.2.2.2.1,hO₀.2.2.2.2.1 2 (by decide),
      hO₀.2.2.2.2.1 4 (by decide)⟩,?_⟩
    intro O' a' t ht hO' ha' hSub hDiffA
    have hh := hDiff O' a' t ht hO' ha' hSub hDiffA 0
    exact ⟨hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2 2 (by decide),
      hh.2.2.2.2 4 (by decide)⟩
  let b := fun a : PolyCoef => T⁻¹ • a
  let bm := fun a : PolyCoef => (-1 : ℝ) • b a
  have hb (a : PolyCoef) (ha : InBox τ (fun _ => U) a) : InBox τ (fun _ => B) (b a) :=
    box_mono (poly_scale_box ha hU (le_max_right _ _)) fun _ _ => hB
  have hbm (a : PolyCoef) (ha : InBox τ (fun _ => U) a) : InBox τ (fun _ => B) (bm a) :=
    box_mono (box_smul (hb a ha) (-1)) fun _ _ => by simp
  have hb0 : InBox τ (fun _ => B) 0 := box_mono (box_zero τ) fun _ _ => zero_le_one.trans hB
  have hs2 (O a) (hO : O.SmallOn g Periods.plane Periods.plane c B)
      (ha : InBox τ (fun _ => U) a) :
      (F O a).second 0 = interpolate T ((F O 0).second 0) ((F O (b a)).second 0)
        ((F O (bm a)).second 0) := by
    have he : T • b a = a := by simp [b,smul_smul,mul_inv_cancel₀ hT'.ne']
    have hh := second_interpolate (F O (b a)) T 0 (hGet O (b a) hO (hb a ha)).1
      (hGet O 0 hO hb0).1
    simpa only [F, he, bm] using hh
  have hs4 (O a) (hO : O.SmallOn g Periods.plane Periods.plane c B)
      (ha : InBox τ (fun _ => U) a) :
      (F O a).fourth 0 = interpolate T ((F O 0).fourth 0) ((F O (b a)).fourth 0)
        ((F O (bm a)).fourth 0) := by
    have he : T • b a = a := by simp [b,smul_smul,mul_inv_cancel₀ hT'.ne']
    have hh := fourth_interpolate (F O (b a)) T 0 (hGet O (b a) hO (hb a ha)).1
      (hGet O 0 hO hb0).1 (hGet O (bm a) hO (hbm a ha)).1
    simpa only [F, he, bm] using hh
  have h0 := (hGet O 0 hO hb0).2.1
  have h1 := (hGet O (b a) hO (hb a ha)).2.1
  have hm := (hGet O (bm a) hO (hbm a ha)).2.1
  refine ⟨?_,?_⟩
  · change StepSeriesBounds (F O a) ω K
    refine ⟨?_,?_,norm_mono h0.energy₂ hKK,norm_mono h0.energy₄ hKK⟩
    · rw [hs2 O a hO ha]
      exact norm_mono (norm_interpolate h0.second h1.second hm.second T) hKA
    · rw [hs4 O a hO ha]
      exact norm_mono (norm_interpolate h0.fourth h1.fourth hm.fourth T) hKA
  · intro O' a' t ht hO' ha' hdiff hdiffA
    have hbd : InBox τ (fun _ => t) (b a - b a') := poly_scale_diff hdiffA ht hT
    have hbmd : InBox τ (fun _ => t) (bm a - bm a') := by
      change InBox τ (fun _ => t) ((-1 : ℝ) • b a - (-1 : ℝ) • b a')
      rw [← smul_sub]
      exact box_mono (box_smul hbd (-1)) fun _ _ => by simp
    have hd0 := (hGet O 0 hO hb0).2.2 O' 0 t ht hO' hb0 hdiff
      (by simpa using box_mono (box_zero τ) (fun _ _ => ht))
    have hd1 := (hGet O (b a) hO (hb a ha)).2.2 O' (b a') t ht hO' (hb a' ha') hdiff hbd
    have hdm := (hGet O (bm a) hO (hbm a ha)).2.2 O' (bm a') t ht hO'
      (hbm a' ha') hdiff hbmd
    have hKdiff : A*(Kb*t) ≤ K*t := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hKA ht
    change StepSeriesDifference (F O a) (F O' a') ω (K*t)
    refine ⟨?_,?_,norm_mono hd0.energy₂ (mul_le_mul_of_nonneg_right hKK ht),
      norm_mono hd0.energy₄ (mul_le_mul_of_nonneg_right hKK ht)⟩
    · rw [hs2 O a hO ha, hs2 O' a' hO' ha', interpolate_sub]
      exact norm_mono (norm_interpolate hd0.second hd1.second hdm.second T) hKdiff
    · rw [hs4 O a hO ha, hs4 O' a' hO' ha', interpolate_sub]
      exact norm_mono (norm_interpolate hd0.fourth hd1.fourth hdm.fourth T) hKdiff

end SigmaModel.FormalContraction

module

public import YMFlow.M456.Proofs.QuadApprox.Setup
public import YMFlow.M456.Proofs.QuadApprox.Four

/-!
# l.quadapprox, helper: the decomposition `𝔣 - 𝒦q = χ_j(𝒦)𝔣 + 𝒦d`

For `s = ψ_j(𝒦)(g ⊗ g)` (scalar), `s_R` its restriction to `Y_R`, `b = 𝒦 𝒲₀^* s_R 𝒲₀`, `χ = χ_j(𝒦)(g ⊗ g)` and
`d = g ⊗ g - b - χ`: `d = 𝒦 𝒲₀^*(s - s_R)𝒲₀` (x.filters' identity `𝒦s = g ⊗ g - χ`, `𝒲₀^* s 𝒲₀ = s`), so
`Σ|d| ≤ 2S · 4 · Σ|s - s_R|(1+|f|)(1+|f'|)`; `b`, `χ`, `d` are absolutely summable, symmetric and vanish on
gradients. Lifts: absolutely summable, `Σ|lift s| = dim Σ|s|`, symmetric.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M456.Proofs.QuadApprox

open YMFlow

variable {N : ℕ} {K : Kern}

/-! ## Linearity -/

theorem goodM_of_abs (hKs : K.IsSymm) {SK : ℝ} (hK : Lib.Misc.RowB K SK) {s : Link ℤ → Link ℤ → ℝ}
    (hs : Summable fun ff : Link ℤ × Link ℤ => |s ff.1 ff.2|) : GoodM K s := fun e e' => by
  set T := ∑' ff : Link ℤ × Link ℤ, |s ff.1 ff.2|
  have hle : ∀ a b, |s a b| ≤ T := fun a b => hs.le_tsum (a, b) fun _ _ => abs_nonneg _
  refine ⟨Summable.of_norm_bounded ((hK e).1.mul_right T) fun f => ?_,
    Summable.of_norm_bounded ((hK e').1.mul_left T) fun f => ?_⟩
  · rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hle f e') (abs_nonneg _)
  · rw [Real.norm_eq_abs, abs_mul, hKs f e']; exact mul_le_mul_of_nonneg_right (hle e f) (abs_nonneg _)

theorem sK_sub {s t : Link ℤ → Link ℤ → ℝ} (hs : GoodM K s) (ht : GoodM K t) :
    sK K (s - t) = sK K s - sK K t := by
  funext e e'
  simp only [sK, Pi.sub_apply, mul_sub, sub_mul]
  rw [Summable.tsum_sub (hs e e').1 (ht e e').1, Summable.tsum_sub (hs e e').2 (ht e e').2]
  ring

theorem sW0_sub {s t : Link ℤ → Link ℤ → ℝ}
    (hs : Summable fun ff : Link ℤ × Link ℤ => |s ff.1 ff.2| * wt ff)
    (ht : Summable fun ff : Link ℤ × Link ℤ => |t ff.1 ff.2| * wt ff) : sW0 (s - t) = sW0 s - sW0 t := by
  funext e e'
  simp only [sW0, Pi.sub_apply]
  rw [← Summable.tsum_sub (summable_sW0_terms hs e e') (summable_sW0_terms ht e e')]
  exact tsum_congr fun ff => by ring

theorem sK_symm (hKs : K.IsSymm) {s : Link ℤ → Link ℤ → ℝ} (hs : ∀ e e', s e e' = s e' e) (e e' : Link ℤ) :
    sK K s e e' = sK K s e' e := by
  unfold sK
  rw [add_comm]
  congr 1 <;> exact tsum_congr fun f => by rw [hs, hKs]; ring

theorem sVanish_sub {s t : Link ℤ → Link ℤ → ℝ} (hs : SVanish s) (ht : SVanish t) : SVanish (s - t) := by
  intro φ e
  simp only [Pi.sub_apply, sub_mul]
  rw [Summable.tsum_sub (summable_mul_gradFin _ φ) (summable_mul_gradFin _ φ), hs, ht, sub_zero]

theorem sVanish_sK_supp {η ν : ℝ} (hcl : InClass η ν K) (hη : 0 < η) {S : Finset (Link ℤ)}
    {t : Link ℤ → Link ℤ → ℝ} (hS : SuppS S t) (ht : SVanish t) : SVanish (sK K t) := by
  intro φ e
  have hK0 := Lib.Taylor.cls_vanishesOnGrad hcl hη φ
  have h1 : ∀ e', sK K t e e' = ∑ f ∈ S, K e f * t f e' + ∑ f ∈ S, t e f * K f e' := fun e' => by
    unfold sK
    congr 1
    · refine tsum_eq_sum fun f hf => ?_
      by_cases h : t f e' = 0
      · rw [h, mul_zero]
      · exact absurd (hS _ _ h).1 hf
    · refine tsum_eq_sum fun f hf => ?_
      by_cases h : t e f = 0
      · rw [h, zero_mul]
      · exact absurd (hS _ _ h).2 hf
  simp_rw [h1, add_mul, Finset.sum_mul]
  rw [Summable.tsum_add (summable_sum fun f _ => summable_mul_gradFin _ φ)
      (summable_sum fun f _ => summable_mul_gradFin _ φ),
    Summable.tsum_finsetSum fun f _ => summable_mul_gradFin _ φ,
    Summable.tsum_finsetSum fun f _ => summable_mul_gradFin _ φ]
  have e1 : ∀ f, ∑' e', K e f * t f e' * gradFin φ e' = K e f * ∑' e', t f e' * gradFin φ e' := fun f => by
    rw [← tsum_mul_left]; exact tsum_congr fun e' => by ring
  have e2 : ∀ f, ∑' e', t e f * K f e' * gradFin φ e' = t e f * ∑' e', K f e' * gradFin φ e' := fun f => by
    rw [← tsum_mul_left]; exact tsum_congr fun e' => by ring
  simp_rw [e1, e2, ht φ, hK0]
  simp

/-! ## Lifts -/

theorem isSymm_liftM {s : Link ℤ → Link ℤ → ℝ} (hs : ∀ e e', s e e' = s e' e) :
    (liftM (N := N) s).IsSymm := fun x y => by
  simp only [liftM]
  by_cases h : x.2 = y.2
  · rw [if_pos h, if_pos h.symm, hs]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem summable_lift_pairs {s : Link ℤ → Link ℤ → ℝ}
    (hs : Summable fun ff : Link ℤ × Link ℤ => |s ff.1 ff.2|) :
    Summable fun p : (Link ℤ × Link ℤ) × (LieIdx N × LieIdx N) =>
      |s p.1.1 p.1.2| * (if p.2.1 = p.2.2 then (1 : ℝ) else 0) :=
  Summable.mul_of_nonneg (f := fun ff : Link ℤ × Link ℤ => |s ff.1 ff.2|)
    (g := fun ab : LieIdx N × LieIdx N => if ab.1 = ab.2 then (1 : ℝ) else 0) hs Summable.of_finite
    (fun _ => abs_nonneg _) fun _ => by positivity

theorem abs_liftM_sw2 (s : Link ℤ → Link ℤ → ℝ) (p : (Link ℤ × Link ℤ) × (LieIdx N × LieIdx N)) :
    |liftM (N := N) s (sw2.symm p).1 (sw2.symm p).2| =
      |s p.1.1 p.1.2| * (if p.2.1 = p.2.2 then (1 : ℝ) else 0) := by
  obtain ⟨⟨e, e'⟩, ⟨α, β⟩⟩ := p
  show |liftM (N := N) s (e, α) (e', β)| = _
  simp only [liftM]
  split_ifs <;> simp

theorem absSummable_liftM {s : Link ℤ → Link ℤ → ℝ}
    (hs : Summable fun ff : Link ℤ × Link ℤ => |s ff.1 ff.2|) : (liftM (N := N) s).AbsSummable := by
  have h := (sw2.summable_iff).2 (summable_lift_pairs (N := N) hs)
  unfold LMat.AbsSummable
  refine h.congr fun xy => ?_
  simp only [Function.comp_apply]
  rw [← abs_liftM_sw2 s (sw2 xy), Equiv.symm_apply_apply]

theorem absSum_liftM {s : Link ℤ → Link ℤ → ℝ} (hs : Summable fun ff : Link ℤ × Link ℤ => |s ff.1 ff.2|) :
    absSum (liftM (N := N) s) = (Fintype.card (LieIdx N) : ℝ) * ∑' ff : Link ℤ × Link ℤ, |s ff.1 ff.2| := by
  have hp := summable_lift_pairs (N := N) hs
  unfold absSum
  rw [← sw2.symm.tsum_eq]
  simp_rw [abs_liftM_sw2]
  rw [hp.tsum_prod' fun ee => hp.prod_factor ee]
  simp_rw [tsum_fintype, ← Finset.mul_sum]
  have hI : ∑ ab : LieIdx N × LieIdx N, (if ab.1 = ab.2 then (1 : ℝ) else 0) = Fintype.card (LieIdx N) := by
    rw [Fintype.sum_prod_type]
    simp [Finset.card_univ]
  simp_rw [hI]
  rw [tsum_mul_right, mul_comm]

end YMFlow.M456.Proofs.QuadApprox

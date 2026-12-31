module

public import YMFlow.M3.Proofs.Slow.TAff

/-!
# l.slow, helper: `Q'` reproduces the affine fields (B:461)

The fine affine field `b⁻¹(c_j + Σ_k (b⁻¹m_e)_k d_{kj})`, translated by `b y`, is affine in each direction; `T̄` of it at `(0,i)` is
`c_i + Σ_k y_k d_{ki} + ½d_{ii}`, the coarse affine field at `(y,i)`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Elementwise

namespace YMFlow.M3.Proofs.Slow

open YMFlow

variable {N : ℕ} {ε : ℝ}

theorem fineAff_translate (b : ℕ) (hb : (b : ℝ) ≠ 0) (y : Pt ℤ) (c : Dir → Lie N) (d : Dir → Dir → Lie N) :
    translate (coarseZ b y) (affineField (fineLinkSites b).pos (fun _ => (b : ℝ)⁻¹) Prod.snd c d) =
      dAff (fun j => (b : ℝ)⁻¹ • (c j + ∑ k, ((y k : ℤ) : ℝ) • d k j + ((2 : ℝ) * b)⁻¹ • d j j))
        (fun k j => ((b : ℝ)⁻¹ * (b : ℝ)⁻¹) • d k j) := by
  funext g
  simp only [translate, affineField, dAff, fineLinkSites, midpt, ptR, coarseZ, Pi.add_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  simp only [mul_add, add_smul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_add, Finset.smul_sum, smul_smul]
  have e1 : ∀ k, (b : ℝ)⁻¹ * ((b : ℝ)⁻¹ * ((b : ℝ) * ((y k : ℤ) : ℝ))) = (b : ℝ)⁻¹ * ((y k : ℤ) : ℝ) := fun k => by
    field_simp
  simp only [e1]
  have e2 : (b : ℝ)⁻¹ * ((b : ℝ)⁻¹ * (1 / 2)) = (b : ℝ)⁻¹ * ((2 : ℝ) * b)⁻¹ := by field_simp
  rw [e2]
  have e3 : ∀ k, (b : ℝ)⁻¹ * ((b : ℝ)⁻¹ * ((g.1 k : ℤ) : ℝ)) = ((g.1 k : ℤ) : ℝ) * ((b : ℝ)⁻¹ * (b : ℝ)⁻¹) :=
    fun k => by ring
  simp only [e3]
  abel

theorem b_ne_zero (K : Construction N ε) : (K.b : ℝ) ≠ 0 := by
  have := K.three_le_b; positivity

/-- **`Q'⁰` maps the fine affine field to the coarse one.** -/
theorem app_Q0_affine (K : Construction N ε) (X : Lie N) (c : Dir → Lie N) (d : Dir → Dir → Lie N) (f : Link ℤ) :
    Lib.Resolvent.app (QprimeKer K X 0) (affineField (fineLinkSites K.b).pos (fun _ => (K.b : ℝ)⁻¹) Prod.snd c d) f =
      affineField linkSites.pos (fun _ => 1) Prod.snd c d f := by
  have hb := b_ne_zero K
  rw [app_Q0, fineAff_translate _ hb, TL_dAff, psi_sum_zero K (fun j => ((K.b : ℝ)⁻¹ * (K.b : ℝ)⁻¹) • d f.2 j), smul_zero, add_zero]
  simp only [affineField, linkSites, midpt, ptR, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, one_smul, smul_add, smul_smul]
  rw [mul_inv_cancel₀ hb, one_smul, one_smul]
  have e : (K.b : ℝ) * ((K.b : ℝ)⁻¹ * ((2 : ℝ) * K.b)⁻¹) + (K.b : ℝ) * (K.b - 1) / 2 * ((K.b : ℝ)⁻¹ * (K.b : ℝ)⁻¹) =
      1 / 2 := by field_simp; ring
  rw [add_assoc, add_assoc, ← add_smul, e, one_mul]

theorem Q0_norm_le (K : Construction N ε) (X : Lie N) : ∃ C : ℝ, ∀ f e, ‖QprimeKer K X 0 f e‖ ≤ C := by
  set T : Dir → Link ℤ → ℝ := fun i g => ∑ β, ‖TL K i (YMFlow.atLink g (lieBasis N β))‖
  have hT : ∀ i g, 0 ≤ T i g := fun i g => by positivity
  refine ⟨∑ i, ∑ g ∈ YMFlow.Lib.Taylor.XB K, T i g, fun f e => ?_⟩
  by_cases hg : (e.1 - coarseZ K.b f.1, e.2) ∈ YMFlow.Lib.Taylor.XB K
  · refine (Matrix.norm_le_iff (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun g _ => hT i g)).2 fun α β => ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ g ∈ YMFlow.Lib.Taylor.XB K, T i g)
      (fun i _ => Finset.sum_nonneg fun g _ => hT i g) (Finset.mem_univ f.2))
    refine le_trans ?_ (Finset.single_le_sum (f := T f.2) (fun g _ => hT f.2 g) hg)
    refine le_trans ?_ (Finset.single_le_sum (f := fun β => ‖TL K f.2 (YMFlow.atLink (e.1 - coarseZ K.b f.1, e.2)
      (lieBasis N β))‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ β))
    rw [Q0_entry]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(lieBasis N).orthonormal.1 α, one_mul]
    rfl
  · rw [Q0_eq_zero K X f e hg, norm_zero]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun g _ => hT i g

theorem Q0_range (K : Construction N ε) (X : Lie N) (f e : Link ℤ)
    (h : (K.R₀ : ℝ) + 1 < ‖linkSites.pos f - (fineLinkSites K.b).pos e‖) : QprimeKer K X 0 f e = 0 := by
  refine Q0_eq_zero K X f e fun hg => absurd h (not_lt.mpr ?_)
  have hb : (0 : ℝ) < K.b := by have := K.three_le_b; positivity
  have hb1 : (1 : ℝ) ≤ K.b := by have := K.three_le_b; exact_mod_cast (by omega : 1 ≤ K.b)
  simp only [YMFlow.Lib.Taylor.XB, ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
    Finset.mem_univ, and_true] at hg
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  have hk := hg k
  simp only [coarseZ, Pi.sub_apply] at hk
  have hk1 : -((K.R₀ : ℝ) * K.b) ≤ (e.1 k : ℝ) - K.b * f.1 k := by
    have := hk.1; exact_mod_cast (by push_cast at this ⊢; linarith)
  have hk2 : (e.1 k : ℝ) - K.b * f.1 k ≤ (K.R₀ : ℝ) * K.b := by
    have := hk.2; exact_mod_cast (by push_cast at this ⊢; linarith)
  set z : ℝ := (K.b : ℝ)⁻¹ * ((e.1 k : ℝ) - K.b * f.1 k)
  have hz1 : -(K.R₀ : ℝ) ≤ z := by
    simp only [z]; rw [le_inv_mul_iff₀ hb]; linarith
  have hz2 : z ≤ K.R₀ := by
    simp only [z]; rw [inv_mul_le_iff₀ hb]; linarith
  have hs : ∀ j : Dir, (0 : ℝ) ≤ (if k = j then 1 else 0) ∧ (if k = j then (1 : ℝ) else 0) ≤ 1 := fun j => by
    split_ifs <;> norm_num
  have hinv : (0 : ℝ) < (K.b : ℝ)⁻¹ ∧ (K.b : ℝ)⁻¹ ≤ 1 := ⟨inv_pos.mpr hb, inv_le_one_of_one_le₀ hb1⟩
  have hv : (linkSites.pos f - (fineLinkSites K.b).pos e) k = -z + (1 / 2) * (if k = f.2 then 1 else 0) -
      (K.b : ℝ)⁻¹ * ((1 / 2) * (if k = e.2 then 1 else 0)) := by
    simp only [linkSites, fineLinkSites, midpt, ptR, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, z]
    field_simp
    ring
  rw [Real.norm_eq_abs, hv, abs_le]
  obtain ⟨h1, h2⟩ := hs f.2
  obtain ⟨h3, h4⟩ := hs e.2
  have h5 : 0 ≤ (K.b : ℝ)⁻¹ * ((1 / 2) * (if k = e.2 then 1 else 0)) := by positivity
  have h6 : (K.b : ℝ)⁻¹ * ((1 / 2) * (if k = e.2 then 1 else 0)) ≤ 1 / 2 := by
    calc _ ≤ 1 * ((1 / 2) * (if k = e.2 then (1 : ℝ) else 0)) :=
          mul_le_mul_of_nonneg_right hinv.2 (by positivity)
      _ ≤ 1 / 2 := by linarith
  constructor <;> linarith

theorem mapsAtZero_of {S S' : Type} {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {F : TKer N S S'} (hF : Lib.Resolvent.RB p p' (F 0))
    {f : S' → Lie N} (hf : Lib.Resolvent.Lin p' f) {g : S → Lie N} (h : Lib.Resolvent.app (F 0) f = g) : F.MapsAtZero f g := by
  obtain ⟨C, -, hC⟩ := Lib.Resolvent.app_bound hF hf
  refine fun s => ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun s' => ?_) (((hC s).1).mul_left (Lib.Resolvent.cN N)),
    by rw [apply_zero_eq, h]⟩
  rw [← mul_assoc]; exact Lib.Resolvent.norm_matAct_le _ _

theorem Q0_RB (K : Construction N ε) (X : Lie N) :
    Lib.Resolvent.RB linkSites.pos (fineLinkSites K.b).pos (QprimeKer K X 0) := by
  obtain ⟨C, hC⟩ := Q0_norm_le K X
  have hb : (0 : ℝ) < (K.b : ℝ)⁻¹ := inv_pos.mpr (by have := K.three_le_b; positivity)
  exact RB_of_range (count_link hb) hC fun f e h => Q0_range K X f e h

/-- **Clause (7) of l.slow: `Q'` reproduces the affine fields.** -/
theorem Q_reproduces (K : Construction N ε) (X : Lie N) :
    (QprimeKer K X).ReproducesAffine linkSites.pos (fun _ => 1) Prod.snd (fineLinkSites K.b).pos
      (fun _ => (K.b : ℝ)⁻¹) Prod.snd := fun c d =>
  mapsAtZero_of (Q0_RB K X) (Lib.Resolvent.lin_affineField _ _ _ c d) (funext fun f => app_Q0_affine K X c d f)

end YMFlow.M3.Proofs.Slow

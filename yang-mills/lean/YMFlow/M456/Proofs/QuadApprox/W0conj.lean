module

public import YMFlow.M456.Proofs.QuadApprox.W0
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.Lib.Torus.Torus01

/-!
# l.quadapprox, helper: `𝒲₀^* s 𝒲₀` on scalar matrices

`W0conj (liftM s) = liftM (sW0 s)`. A row which vanishes on finitely supported gradients and decays faster
than `1/|e|` vanishes on the gradients of functions of linear growth (`tsum_mul_grad_eq_zero`, by truncation and
dominated convergence; this is (e.gradinv) of the paper for linear forms), so `sW0 s = s` for symmetric `s` which
vanish on gradients (`sW0_eq_self`). For finitely supported `s`: `sW0 s` is a finite sum, it vanishes on
gradients (`sVanish_sW0`), it is supported in `Y_R` when `s` is (`sW0_supp`), and it is symmetric.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow.M456.Proofs.QuadApprox

open YMFlow YMFlow.Lib.OneStep

variable {N : ℕ}

/-- `‖z‖₁ = Σ_α |z_α|`. -/
def nrm (z : Pt ℤ) : ℝ := ∑ a : Dir, |(z a : ℝ)|

theorem nrm_nonneg (z : Pt ℤ) : 0 ≤ nrm z := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem nrm_tgt_le (e : Link ℤ) : nrm e.tgt ≤ nrm e.1 + 1 := by
  unfold nrm Link.tgt
  have h : ∀ a : Dir, |((e.1 + unit e.2 : Pt ℤ) a : ℝ)| ≤ |(e.1 a : ℝ)| + if a = e.2 then 1 else 0 := by
    intro a
    simp only [Pi.add_apply, unit, Pi.single_apply, Int.cast_add]
    split_ifs
    · simpa using abs_add_le (e.1 a : ℝ) 1
    · simp
  refine (Finset.sum_le_sum fun a _ => h a).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- `ψ` restricted to the cube `[-L, L]⁴`. -/
def truncF (ψ : Pt ℤ → ℝ) (L : ℕ) : Pt ℤ →₀ ℝ :=
  Finsupp.onFinset (Lib.Torus.cubeN L) (fun z => if z ∈ Lib.Torus.cubeN L then ψ z else 0) fun z hz => by
    by_contra h
    exact hz (if_neg h)

theorem truncF_apply (ψ : Pt ℤ → ℝ) (L : ℕ) (z : Pt ℤ) : truncF ψ L z = if z ∈ Lib.Torus.cubeN L then ψ z else 0 := rfl

theorem mem_cubeF_of_le {z : Pt ℤ} {L : ℕ} (h : ∀ a, (z a).natAbs ≤ L) : z ∈ Lib.Torus.cubeN L := by
  simp only [Lib.Torus.cubeN, Fintype.mem_piFinset, Finset.mem_Icc]
  intro a
  have := h a
  omega

/-- Vanishing on finitely supported gradients extends to gradients of functions of linear growth. -/
theorem tsum_mul_grad_eq_zero {v : Link ℤ → ℝ} (hv : Summable fun e => |v e| * (1 + nrm e.1))
    (hp : PerpGrad v) {ψ : Pt ℤ → ℝ} {B : ℝ} (hψ : ∀ z, |ψ z| ≤ B * (1 + nrm z)) :
    ∑' e, v e * grad ψ e = 0 := by
  have hB : 0 ≤ B := by
    have := (abs_nonneg _).trans (hψ 0)
    have h1 : 0 < 1 + nrm 0 := by have := nrm_nonneg 0; linarith
    exact nonneg_of_mul_nonneg_left this h1
  have hlim : Tendsto (fun L : ℕ => ∑' e, v e * gradFin (truncF ψ L) e) atTop (𝓝 (∑' e, v e * grad ψ e)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun e => 3 * B * (|v e| * (1 + nrm e.1)))
      (hv.mul_left _) (fun e => ?_) (Eventually.of_forall fun L e => ?_)
    · refine tendsto_const_nhds.congr' ?_
      rw [EventuallyEq, eventually_atTop]
      refine ⟨∑ a : Dir, (e.1 a).natAbs + 1, fun L hL => ?_⟩
      have hle : ∀ a, (e.1 a).natAbs + 1 ≤ L := fun a => by
        have := Finset.single_le_sum (f := fun b : Dir => (e.1 b).natAbs) (fun b _ => Nat.zero_le _)
          (Finset.mem_univ a)
        omega
      have h1 : e.1 ∈ Lib.Torus.cubeN L := mem_cubeF_of_le fun a => by have := hle a; omega
      have h2 : e.tgt ∈ Lib.Torus.cubeN L := mem_cubeF_of_le fun a => by
        have := hle a
        simp only [Link.tgt, Pi.add_apply, unit, Pi.single_apply]
        split_ifs <;> omega
      simp only [gradFin_apply, grad, truncF_apply, if_pos h1, if_pos h2]
    · rw [gradFin_apply, Real.norm_eq_abs, abs_mul, grad]
      have h1 : |truncF ψ L e.tgt - truncF ψ L e.1| ≤ B * (1 + nrm e.tgt) + B * (1 + nrm e.1) := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
        · rw [truncF_apply]; split_ifs
          · exact hψ _
          · simp only [abs_zero]; have := nrm_nonneg e.1; have := nrm_nonneg e.tgt; positivity
      have h2 := nrm_tgt_le e
      have h3 := nrm_nonneg e.1
      calc |v e| * |truncF ψ L e.tgt - truncF ψ L e.1|
          ≤ |v e| * (B * (1 + nrm e.tgt) + B * (1 + nrm e.1)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ ≤ |v e| * (3 * B * (1 + nrm e.1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _); nlinarith
        _ = 3 * B * (|v e| * (1 + nrm e.1)) := by ring
  have h0 : ∀ L : ℕ, ∑' e, v e * gradFin (truncF ψ L) e = 0 := fun L => hp _
  simp only [h0] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-! ## Scalar `𝒲₀^* s 𝒲₀` -/

/-- `(𝒲₀^* s 𝒲₀)(e,e') = Σ_{f,f'} w(f,e) s(f,f') w(f',e')`. -/
def sW0 (s : Link ℤ → Link ℤ → ℝ) : Link ℤ → Link ℤ → ℝ :=
  fun e e' => ∑' ff : Link ℤ × Link ℤ, W0Kern ff.1 e * s ff.1 ff.2 * W0Kern ff.2 e'

theorem W0conj_liftM (s : Link ℤ → Link ℤ → ℝ) : W0conj (liftM (N := N) s) = liftM (sW0 s) := by
  funext x y
  simp only [W0conj, liftM, sW0]
  by_cases h : x.2 = y.2
  · simp only [h, if_true]
  · simp only [h, if_false, mul_zero, zero_mul, tsum_zero]

theorem abs_W0_le (f e : Link ℤ) : |W0Kern f e| ≤ 2 * nrm f.1 + 2 := by
  have h1 := le_trans ((summable_abs_W0 f).le_tsum e fun _ _ => abs_nonneg _) (tsum_abs_W0_le f)
  have h2 := length_loopL_le f.1 f.2
  have h3 : ((loopL f.1 f.2).length : ℝ) ≤ 2 * nrm f.1 + 2 := by
    have : ((loopL f.1 f.2).length : ℝ) ≤ ((2 * ∑ a : Dir, (f.1 a).natAbs + 2 : ℕ) : ℝ) := by exact_mod_cast h2
    refine this.trans (le_of_eq ?_)
    push_cast
    unfold nrm
    congr 2
    exact Finset.sum_congr rfl fun a _ => by rw [Nat.cast_natAbs, Int.cast_abs]
  linarith

/-- A row decaying faster than `1/|e|` and vanishing on gradients is reproduced by the columns of `𝒲₀`. -/
theorem tsum_mul_W0_col {v : Link ℤ → ℝ} (hv : Summable fun e => |v e| * (1 + nrm e.1)) (hp : PerpGrad v)
    (x : Link ℤ) : HasSum (fun f => v f * W0Kern f x) (v x) := by
  have hphi : ∀ z, |phiCol x z| ≤ 1 * (1 + nrm z) := fun z => by
    have := abs_phiCol_le x z; unfold nrm; linarith
  have hsg : Summable fun f => v f * grad (phiCol x) f := by
    refine Summable.of_norm_bounded (hv.mul_left 3) fun f => ?_
    rw [Real.norm_eq_abs, abs_mul, grad]
    have h1 := (abs_sub (phiCol x f.tgt) (phiCol x f.1)).trans (add_le_add (hphi f.tgt) (hphi f.1))
    have h2 := nrm_tgt_le f
    have h3 := nrm_nonneg f.1
    calc |v f| * |phiCol x f.tgt - phiCol x f.1| ≤ |v f| * (3 * (1 + nrm f.1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = 3 * (|v f| * (1 + nrm f.1)) := by ring
  have hz := tsum_mul_grad_eq_zero hv hp hphi
  have hd : HasSum (fun f => v f * unitField x f) (v x) := by
    have : (fun f => v f * unitField x f) = fun f => if f = x then v x else 0 := by
      funext f; rw [unitField_apply]; split_ifs with h
      · subst h; simp
      · simp
    rw [this]; exact hasSum_ite_eq _ _
  have := hd.sub hsg.hasSum
  rw [hz, sub_zero] at this
  refine this.congr_fun fun f => ?_
  rw [W0Kern_col]; ring

theorem summable_sW0_terms {s : Link ℤ → Link ℤ → ℝ}
    (hw : Summable fun ff : Link ℤ × Link ℤ => |s ff.1 ff.2| * ((1 + nrm ff.1.1) * (1 + nrm ff.2.1)))
    (e e' : Link ℤ) :
    Summable fun ff : Link ℤ × Link ℤ => W0Kern ff.1 e * s ff.1 ff.2 * W0Kern ff.2 e' := by
  refine Summable.of_norm_bounded (hw.mul_left 4) fun ff => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 := abs_W0_le ff.1 e
  have h2 := abs_W0_le ff.2 e'
  have h3 := abs_nonneg (s ff.1 ff.2)
  have h4 := abs_nonneg (W0Kern ff.1 e)
  have h5 := nrm_nonneg ff.1.1
  calc |W0Kern ff.1 e| * |s ff.1 ff.2| * |W0Kern ff.2 e'|
      ≤ (2 * nrm ff.1.1 + 2) * |s ff.1 ff.2| * (2 * nrm ff.2.1 + 2) := by gcongr
    _ = 4 * (|s ff.1 ff.2| * ((1 + nrm ff.1.1) * (1 + nrm ff.2.1))) := by ring

/-- `𝒲₀^* s 𝒲₀ = s` for a symmetric `s` which vanishes on gradients and decays. -/
theorem sW0_eq_self {s : Link ℤ → Link ℤ → ℝ} (hsym : ∀ e e', s e e' = s e' e) (hvan : SVanish s)
    (hw : Summable fun ff : Link ℤ × Link ℤ => |s ff.1 ff.2| * ((1 + nrm ff.1.1) * (1 + nrm ff.2.1))) :
    sW0 s = s := by
  funext e e'
  have hrow : ∀ f, Summable fun f' => |s f f'| * (1 + nrm f'.1) := fun f => by
    have := hw.prod_factor f
    have h0 : ∀ f' : Link ℤ, 0 ≤ nrm f'.1 := fun f' => nrm_nonneg f'.1
    refine Summable.of_nonneg_of_le (fun f' => mul_nonneg (abs_nonneg _) (by linarith [h0 f'])) (fun f' => ?_) this
    simp only
    have h1 := nrm_nonneg f.1; have h2 := h0 f'
    have h3 := abs_nonneg (s f f')
    nlinarith [mul_nonneg h3 (by linarith : (0:ℝ) ≤ 1 + nrm f'.1)]
  have hsum := summable_sW0_terms hw e e'
  have hinner : ∀ f, ∑' f', W0Kern f e * s f f' * W0Kern f' e' = W0Kern f e * s f e' := fun f => by
    simp_rw [mul_assoc]
    rw [tsum_mul_left, (tsum_mul_W0_col (hrow f) (fun φ => hvan φ f) e').tsum_eq]
  unfold sW0
  rw [hsum.tsum_prod]
  simp_rw [hinner]
  have := tsum_mul_W0_col (hrow e') (fun φ => hvan φ e') e
  rw [← hsym e' e, ← this.tsum_eq]
  exact tsum_congr fun f => by rw [hsym f e']; ring

/-! ## Finitely supported matrices -/

/-- `s` vanishes outside `S × S`. -/
def SuppS (S : Finset (Link ℤ)) (s : Link ℤ → Link ℤ → ℝ) : Prop := ∀ e e', s e e' ≠ 0 → e ∈ S ∧ e' ∈ S

theorem sW0_eq_sum {S : Finset (Link ℤ)} {s : Link ℤ → Link ℤ → ℝ} (hs : SuppS S s) (e e' : Link ℤ) :
    sW0 s e e' = ∑ ff ∈ S ×ˢ S, W0Kern ff.1 e * s ff.1 ff.2 * W0Kern ff.2 e' := by
  unfold sW0
  refine tsum_eq_sum fun ff hff => ?_
  by_cases h : s ff.1 ff.2 = 0
  · rw [h]; ring
  · exact absurd (Finset.mem_product.2 (hs _ _ h)) hff

theorem sVanish_sW0 {S : Finset (Link ℤ)} {s : Link ℤ → Link ℤ → ℝ} (hs : SuppS S s) : SVanish (sW0 s) := by
  intro φ e
  simp_rw [sW0_eq_sum hs, Finset.sum_mul]
  rw [Summable.tsum_finsetSum fun ff _ => summable_mul_gradFin _ φ]
  refine Finset.sum_eq_zero fun ff _ => ?_
  simp_rw [mul_assoc]
  rw [tsum_mul_left, tsum_mul_left]
  have := W0_grad ff.2 (⇑φ)
  simp_rw [← gradFin_apply] at this
  rw [this, mul_zero, mul_zero]

theorem sW0_symm {s : Link ℤ → Link ℤ → ℝ} (hsym : ∀ e e', s e e' = s e' e) (e e' : Link ℤ) :
    sW0 s e e' = sW0 s e' e := by
  unfold sW0
  rw [← (Equiv.prodComm (Link ℤ) (Link ℤ)).tsum_eq]
  exact tsum_congr fun ff => by simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hsym ff.2]; ring

theorem sW0_supp {R : ℕ} {s : Link ℤ → Link ℤ → ℝ} (hs : ∀ e e', s e e' ≠ 0 → InBox R e ∧ InBox R e')
    {e e' : Link ℤ} (h : sW0 s e e' ≠ 0) : InBox R e ∧ InBox R e' := by
  unfold sW0 at h
  obtain ⟨ff, hff⟩ : ∃ ff : Link ℤ × Link ℤ, W0Kern ff.1 e * s ff.1 ff.2 * W0Kern ff.2 e' ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (by simp [hc])
  have h1 : W0Kern ff.1 e ≠ 0 := fun h0 => hff (by rw [h0]; ring)
  have h2 : s ff.1 ff.2 ≠ 0 := fun h0 => hff (by rw [h0]; ring)
  have h3 : W0Kern ff.2 e' ≠ 0 := fun h0 => hff (by rw [h0]; ring)
  exact ⟨inBox_of_W0 (hs _ _ h2).1 h1, inBox_of_W0 (hs _ _ h2).2 h3⟩

end YMFlow.M456.Proofs.QuadApprox

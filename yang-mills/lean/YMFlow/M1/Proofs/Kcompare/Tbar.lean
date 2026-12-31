module

public import YMFlow.M1.Proofs.Kcompare.Large
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.LatticeSym.LatticeSym03
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.OneStep.OneStep01

/-!
# Kcompare, helper: `T̄^Λ` is local, with bounded rows (Step 2)

`T̄^Λ(f, e) = T̄(periodic 1_e)(lift f)` is a finite combination of indicators `[proj g = e]` over the
fine links `g` read by `T̄` at the lift of `f`. Hence `Σ_e |T̄^Λ(f,e)| ≤ C_T` and `T̄^Λ(f,e) ≠ 0` only if
`|e - bf| ≤ c_R`, with constants of the block parameters only.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open YMFlow

variable {L : ℕ+}

/-- A combination of indicators of a finite family of links. -/
def indSum {κ : Type} (T : Finset κ) (w : κ → ℝ) (π : κ → Link (Torus L)) (e : Link (Torus L)) : ℝ :=
  ∑ k ∈ T, w k * (if π k = e then 1 else 0)

theorem sum_abs_indSum_le {κ : Type} (T : Finset κ) (w : κ → ℝ) (π : κ → Link (Torus L)) :
    ∑ e, |indSum T w π e| ≤ ∑ k ∈ T, |w k| := by
  classical
  calc ∑ e, |indSum T w π e| ≤ ∑ e, ∑ k ∈ T, |w k| * (if π k = e then 1 else 0) := by
        refine Finset.sum_le_sum fun e _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
        split_ifs <;> simp
    _ = ∑ k ∈ T, |w k| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum, Finset.sum_ite_eq]
        simp

theorem exists_of_indSum_ne {κ : Type} {T : Finset κ} {w : κ → ℝ} {π : κ → Link (Torus L)}
    {e : Link (Torus L)} (h : indSum T w π e ≠ 0) : ∃ k ∈ T, π k = e := by
  by_contra hc
  push Not at hc
  exact h (Finset.sum_eq_zero fun k hk => by rw [if_neg (hc k hk), mul_zero])

theorem periodic_single (e : Link (Torus L)) (g : Link ℤ) :
    periodic L (Pi.single e (1 : ℝ)) g = if projLink L g = e then 1 else 0 := by
  unfold periodic
  rw [Pi.single_apply]

/-- `T̄^Λ(f, ·)` as three combinations of indicators. -/
theorem TbT_eq_ind (p : BlockParams) (Lc Lf : ℕ+) (f : Link (Torus Lc)) (e : Link (Torus Lf)) :
    TbT p Lc Lf f e =
      ((centredCube p.b).card : ℝ)⁻¹ ^ p.r *
        indSum ((Fintype.piFinset fun _ : Fin p.r => centredCube p.b) ×ˢ Finset.range p.b)
          (fun _ => 1) (fun cj => projLink Lf
            (coarseZ p.b (liftLink f).1 + ∑ k, cj.1 k + (cj.2 : ℤ) • unit (liftLink f).2,
              (liftLink f).2)) e +
      (indSum (ballLinks (p.R₀ * p.b)) p.ψ
          (fun g => projLink Lf (g.1 + coarseZ p.b (liftLink f).tgt, g.2)) e -
        indSum (ballLinks (p.R₀ * p.b)) p.ψ
          (fun g => projLink Lf (g.1 + coarseZ p.b (liftLink f).1, g.2)) e) := by
  unfold TbT BlockParams.Tb TbarM indSum
  simp only [periodic_single, smul_eq_mul, one_mul]
  rw [Finset.sum_product]

/-- The row constant of `T̄^Λ`. -/
def CT (p : BlockParams) : ℝ :=
  ((centredCube p.b).card : ℝ)⁻¹ ^ p.r *
      ((Fintype.piFinset fun _ : Fin p.r => centredCube p.b) ×ˢ Finset.range p.b).card +
    2 * ∑ g ∈ ballLinks (p.R₀ * p.b), |p.ψ g|

theorem CT_nonneg (p : BlockParams) : 0 ≤ CT p := by
  unfold CT
  have : 0 ≤ ∑ g ∈ ballLinks (p.R₀ * p.b), |p.ψ g| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  positivity

/-- **Rows of `T̄^Λ`**: `Σ_e |T̄^Λ(f,e)| ≤ C_T`. -/
theorem sum_abs_TbT_le (p : BlockParams) (Lc Lf : ℕ+) (f : Link (Torus Lc)) :
    ∑ e, |TbT p Lc Lf f e| ≤ CT p := by
  simp_rw [TbT_eq_ind]
  set c : ℝ := ((centredCube p.b).card : ℝ)⁻¹ ^ p.r
  have hc : 0 ≤ c := by positivity
  set T1 := (Fintype.piFinset fun _ : Fin p.r => centredCube p.b) ×ˢ Finset.range p.b
  set I1 := indSum (L := Lf) T1 (fun _ => 1) (fun cj => projLink Lf
            (coarseZ p.b (liftLink f).1 + ∑ k, cj.1 k + (cj.2 : ℤ) • unit (liftLink f).2,
              (liftLink f).2))
  set I2 := indSum (ballLinks (p.R₀ * p.b)) p.ψ
          (fun g => projLink Lf (g.1 + coarseZ p.b (liftLink f).tgt, g.2))
  set I3 := indSum (ballLinks (p.R₀ * p.b)) p.ψ
          (fun g => projLink Lf (g.1 + coarseZ p.b (liftLink f).1, g.2))
  have h1 := sum_abs_indSum_le T1 (fun _ => (1 : ℝ)) (fun cj => projLink Lf
            (coarseZ p.b (liftLink f).1 + ∑ k, cj.1 k + (cj.2 : ℤ) • unit (liftLink f).2,
              (liftLink f).2))
  have h2 := sum_abs_indSum_le (ballLinks (p.R₀ * p.b)) p.ψ
          (fun g => projLink Lf (g.1 + coarseZ p.b (liftLink f).tgt, g.2))
  have h3 := sum_abs_indSum_le (ballLinks (p.R₀ * p.b)) p.ψ
          (fun g => projLink Lf (g.1 + coarseZ p.b (liftLink f).1, g.2))
  simp only [abs_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  calc ∑ e, |c * I1 e + (I2 e - I3 e)| ≤ ∑ e, (c * |I1 e| + (|I2 e| + |I3 e|)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        calc |c * I1 e + (I2 e - I3 e)| ≤ |c * I1 e| + |I2 e - I3 e| := abs_add_le _ _
          _ ≤ c * |I1 e| + (|I2 e| + |I3 e|) := by
              rw [abs_mul, abs_of_nonneg hc]
              exact add_le_add le_rfl (abs_sub _ _)
    _ = c * ∑ e, |I1 e| + (∑ e, |I2 e| + ∑ e, |I3 e|) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ CT p := by
        unfold CT
        have := mul_le_mul_of_nonneg_left h1 hc
        linarith

/-! ## Locality -/

/-- The locality radius of `T̄`. -/
def cR (p : BlockParams) : ℕ := p.r * p.b + p.b + p.R₀ * p.b + p.b

theorem coarsePt_eq {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (y : Pt (Torus Lc)) :
    coarsePt h y = proj Lf (coarseZ b (liftPt y)) := by
  funext i
  simp [coarsePt, proj, coarseZ, liftPt]

/-- **Locality of `T̄^Λ`**: `T̄^Λ(f,e) ≠ 0` only if `|e - bf| ≤ c_R`. -/
theorem pdist_of_TbT_ne (p : BlockParams) {Lc Lf : ℕ+} (h : (Lf : ℕ) = p.b * Lc)
    {f : Link (Torus Lc)} {e : Link (Torus Lf)} (hne : TbT p Lc Lf f e ≠ 0) :
    pdist e.1 (coarsePt h f.1) ≤ cR p := by
  rw [TbT_eq_ind] at hne
  rw [coarsePt_eq h]
  have hb : ∀ x : Pt ℤ, (∀ i, |x i - coarseZ p.b (liftPt f.1) i| ≤ (cR p : ℤ)) →
      projLink Lf (x, e.2) = e → pdist e.1 (proj Lf (coarseZ p.b (liftPt f.1))) ≤ cR p := by
    intro x hx he
    rw [← he]
    exact (Lib.LatticeSym.pdist_proj_le Lf _ _).trans (Lib.LatticeSym.pdist_le_of hx)
  by_cases h1 : indSum ((Fintype.piFinset fun _ : Fin p.r => centredCube p.b) ×ˢ Finset.range p.b)
          (fun _ => (1 : ℝ)) (fun cj => projLink Lf
            (coarseZ p.b (liftLink f).1 + ∑ k, cj.1 k + (cj.2 : ℤ) • unit (liftLink f).2,
              (liftLink f).2)) e = 0
  · by_cases h2 : indSum (ballLinks (p.R₀ * p.b)) p.ψ
          (fun g => projLink Lf (g.1 + coarseZ p.b (liftLink f).tgt, g.2)) e = 0
    · have h3 : indSum (ballLinks (p.R₀ * p.b)) p.ψ
          (fun g => projLink Lf (g.1 + coarseZ p.b (liftLink f).1, g.2)) e ≠ 0 := by
        intro h3; apply hne; rw [h1, h2, h3]; ring
      obtain ⟨g, hg, hge⟩ := exists_of_indSum_ne h3
      refine hb _ (fun i => ?_) (by rw [← hge]; rfl)
      have hgi := Fintype.mem_piFinset.1 (Finset.mem_product.1 hg).1 i
      rw [Finset.mem_Icc] at hgi
      simp only [Pi.add_apply, liftLink, add_sub_cancel_right]
      have h0 : (0 : ℤ) ≤ p.r * p.b := by positivity
      have h0' : (0 : ℤ) ≤ p.b := by positivity
      push_cast at hgi
      rw [abs_le]; unfold cR; push_cast; constructor <;> linarith [hgi.1, hgi.2]
    · obtain ⟨g, hg, hge⟩ := exists_of_indSum_ne h2
      refine hb _ (fun i => ?_) (by rw [← hge]; rfl)
      have hgi := Fintype.mem_piFinset.1 (Finset.mem_product.1 hg).1 i
      rw [Finset.mem_Icc] at hgi
      have hu := Lib.Misc.abs_unit_le f.2 i
      rw [abs_le] at hu
      simp only [liftLink, Link.tgt, coarseZ, Pi.add_apply]
      have h0 : (0 : ℤ) ≤ p.r * p.b := by positivity
      have h0' : (0 : ℤ) ≤ p.b := by positivity
      have hbu : |(p.b : ℤ) * unit f.2 i| ≤ p.b := by
        rw [abs_mul, abs_of_nonneg h0']
        have := Lib.Misc.abs_unit_le f.2 i
        nlinarith [abs_nonneg (unit f.2 i : ℤ)]
      rw [abs_le] at hbu
      push_cast at hgi
      rw [abs_le]; unfold cR; push_cast
      constructor <;> nlinarith [hgi.1, hgi.2, hbu.1, hbu.2]
  · obtain ⟨cj, hcj, hge⟩ := exists_of_indSum_ne h1
    refine hb _ (fun i => ?_) (by rw [← hge]; rfl)
    have hc := (@Lib.OneStep.abs_sum_centred_le p _ (Finset.mem_product.1 hcj).1 i)
    have hj := Finset.mem_range.1 (Finset.mem_product.1 hcj).2
    have hu := Lib.Misc.abs_unit_le (liftLink f).2 i
    rw [abs_le] at hc hu
    simp only [liftLink, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [abs_le]; unfold cR; push_cast at hc ⊢
    have hj' : (0 : ℤ) ≤ cj.2 ∧ (cj.2 : ℤ) ≤ p.b := ⟨by positivity, by exact_mod_cast hj.le⟩
    have hu' : |(cj.2 : ℤ) * unit f.2 i| ≤ p.b := by
      rw [abs_mul, abs_of_nonneg hj'.1]
      have := Lib.Misc.abs_unit_le f.2 i
      nlinarith [abs_nonneg (unit f.2 i : ℤ)]
    rw [abs_le] at hu'
    constructor <;> nlinarith [hc.1, hc.2, hu'.1, hu'.2]

end YMFlow.M1.Kcompare

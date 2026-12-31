module

public import Phi44Eps.Statements.S16.Facts

/-!
# Changing the centre of an observation

The logarithmic weight and the comparison with the source amplitude
are from e.obs.size (paper, lines 6008–6011).
-/

namespace Phi44Eps.Proofs

private theorem torusNorm_triangle_size {N : ℕ} (u v : TorusSite N) :
    torusNorm (u + v) ≤ torusNorm u + torusNorm v := by
  have hrep (i : Fin 3) :
      (torusRep (u + v) i).natAbs ≤ (torusRep u i + torusRep v i).natAbs := by
    simp only [torusRep, Pi.add_apply, Int.natAbs_neg, ← neg_add]
    simpa only [neg_add, add_comm (-v i) (-u i)] using ZMod.natAbs_valMinAbs_add_le (-u i) (-v i)
  have hcoord (i : Fin 3) :
      |(torusRep (u + v) i : ℝ)| ≤ |((torusRep u i + torusRep v i : ℤ) : ℝ)| := by
    exact_mod_cast (show |torusRep (u + v) i| ≤ |torusRep u i + torusRep v i| by
      simp only [Int.abs_eq_natAbs]
      exact_mod_cast hrep i)
  have hmin : torusNorm (u + v) ≤ siteNorm (torusRep u + torusRep v) := by
    unfold torusNorm
    rw [siteNorm_eq, siteNorm_eq]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => sq_le_sq.mpr (hcoord i))
  refine hmin.trans ?_
  have hsum : siteToSpace (torusRep u + torusRep v) =
      siteToSpace (torusRep u) + siteToSpace (torusRep v) := by
    ext i
    simp [siteToSpace]
  simpa only [torusNorm, siteNorm, hsum] using
    norm_add_le (siteToSpace (torusRep u)) (siteToSpace (torusRep v))

private noncomputable def sizeWeight (a : ℝ) : ℝ := √(Real.log (Real.exp 1 + a))

private theorem log_size_ge_one {a : ℝ} (ha : 0 ≤ a) : 1 ≤ Real.log (Real.exp 1 + a) := by
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right ha)

private theorem sizeWeight_one_le {a : ℝ} (ha : 0 ≤ a) : 1 ≤ sizeWeight a :=
  Real.one_le_sqrt.mpr (log_size_ge_one ha)

private theorem sizeWeight_mul {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd0 : 0 ≤ d) (hd : d ≤ a + b) :
    sizeWeight d ≤ sizeWeight a * sizeWeight b := by
  have hmajor : Real.exp 1 + d ≤ (Real.exp 1 + a) * (Real.exp 1 + b) / Real.exp 1 := by
    rw [le_div_iff₀ (Real.exp_pos 1)]
    nlinarith only [mul_nonneg ha hb, mul_le_mul_of_nonneg_right hd (Real.exp_pos 1).le]
  have hlog : Real.log (Real.exp 1 + d) ≤ Real.log (Real.exp 1 + a) * Real.log (Real.exp 1 + b) := by
    have h := Real.log_le_log (by positivity : 0 < Real.exp 1 + d) hmajor
    rw [Real.log_div (by positivity) (Real.exp_ne_zero _), Real.log_mul (by positivity) (by positivity),
      Real.log_exp] at h
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr (log_size_ge_one ha))
      (sub_nonneg.mpr (log_size_ge_one hb))]
  unfold sizeWeight
  rw [← Real.sqrt_mul (by linarith only [log_size_ge_one ha])]
  exact Real.sqrt_le_sqrt hlog

private theorem sizeWeight_le_linear {a : ℝ} (ha : 0 ≤ a) : sizeWeight a ≤ 1 + a := by
  have hexp : 1 ≤ Real.exp 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num)
  have harg : Real.exp 1 + a ≤ Real.exp 1 * (1 + a) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hexp) ha]
  have hlog := Real.log_le_log (by positivity : 0 < Real.exp 1 + a) harg
  rw [Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp] at hlog
  have hlinear := Real.log_le_sub_one_of_pos (show 0 < 1 + a by positivity)
  unfold sizeWeight
  apply (Real.sqrt_le_iff).2
  exact ⟨by positivity, by nlinarith only [hlog, hlinear, ha, sq_nonneg a]⟩

/-- Change the centre of the size and compare it with the source amplitude. -/
public theorem obsSizeShift : ObsSizeShift.Stmt := by
  intro N _ ε R h x y hR
  let f (z : TorusSite N) := R ^ ((3 + alphaExp ε) / 2) * |h z|
  let d (u v : TorusSite N) := torusNorm (u - v) / R
  have hd (u v : TorusSite N) : 0 ≤ d u v := div_nonneg (norm_nonneg _) hR.le
  have hw (u v : TorusSite N) : 0 < sizeWeight (d u v) :=
    one_pos.trans_le (sizeWeight_one_le (hd u v))
  have hf (z : TorusSite N) : 0 ≤ f z := by dsimp [f]; positivity
  change 1 + (⨆ z, f z / sizeWeight (d z x)) ≤ sizeWeight (d x y) *
      (1 + ⨆ z, f z / sizeWeight (d z y)) ∧
    1 + (⨆ z, f z / (1 + d z x)) ≤ 1 + ⨆ z, f z / sizeWeight (d z x)
  constructor
  · have hsup : (⨆ z, f z / sizeWeight (d z x)) ≤
        sizeWeight (d x y) * (⨆ z, f z / sizeWeight (d z y)) := by
      apply ciSup_le
      intro z
      have htriangle : d z y ≤ d x y + d z x := by
        dsimp only [d]
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hR.le
        simpa only [sub_add_sub_cancel, add_comm (torusNorm (z - x))] using
          torusNorm_triangle_size (z - x) (x - y)
      have hweights := sizeWeight_mul (hd x y) (hd z x) (hd z y) htriangle
      calc
        f z / sizeWeight (d z x) ≤ sizeWeight (d x y) * (f z / sizeWeight (d z y)) := by
          rw [← mul_div_assoc, div_le_div_iff₀ (hw z x) (hw z y)]
          simpa only [mul_assoc, mul_comm (f z) (sizeWeight (d x y)), ← mul_left_comm (f z)] using
            mul_le_mul_of_nonneg_left hweights (hf z)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_ciSup (f := fun z => f z / sizeWeight (d z y)) (Set.finite_range _).bddAbove z) (hw x y).le
    rw [mul_add, mul_one]
    exact add_le_add (sizeWeight_one_le (hd x y)) hsup
  · apply add_le_add_right
    apply ciSup_le
    intro z
    calc
      f z / (1 + d z x) ≤ f z / sizeWeight (d z x) :=
        div_le_div_of_nonneg_left (hf z) (hw z x) (sizeWeight_le_linear (hd z x))
      _ ≤ _ := le_ciSup (f := fun z => f z / sizeWeight (d z x)) (Set.finite_range _).bddAbove z

end Phi44Eps.Proofs

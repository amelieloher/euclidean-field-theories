module

public import SigmaModel.Proofs.Grad.StripSigma.BlockComparison
import SigmaModel.Proofs.Grad.StripSigma.ReferenceTrace
import SigmaModel.Proofs.Grad.StripSigma.DensityComparison
import SigmaModel.Proofs.Grad.StripMass.Input
import SigmaModel.Proofs.Grad.StripMass.Mass

/-!
# From aligned covariance bounds to the sigma estimate (P2:L3276–3292)

The plane estimate is read against both kinds of period, before matching blocks.
The constants in the block estimate depend only on the scalar decay data.
-/

public section

namespace SigmaModel.GradStripSigma

open Compact SigmaModel.Grad SigmaModel.Pred GradStripColumns

private theorem period_error_le {g gb : Grid} (hg : g.Legal) (hle : g.fine ≤ gb.fine)
    {r : ℝ} (hr : 0 < r) (Y : Lattice) :
    Real.exp (-r * gb.fine / g.L) ≤
      (1+1/r)*Real.sqrt g.L * gradCutWeight g.coarse Y := by
  have hL : 1 ≤ g.L := by have := hg.2.1; omega
  have hd := (cut_le_coarse g Y).trans
    ((show g.coarse ≤ g.fine by
      exact (Nat.le_mul_of_pos_left _ (by omega : 0 < g.L)).trans hg.2.2.1).trans hle)
  refine (Real.exp_le_exp.mpr ?_).trans (exp_le_cutWeight hr hL g.coarse Y)
  have hd' : (cutDistance ((Periods.square g.coarse g.coarse).proj Y) : ℝ) ≤ gb.fine := by
    exact_mod_cast hd
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hd' (by linarith))
    (Nat.cast_nonneg _)

/-- The plane entry comparison suffices for the target estimate. The two entries
needed in each row are the entry with that row index and the distant diagonal. -/
theorem sigma_estimate_of_aligned_covariance {s a BW B : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hBW : 0 < BW) (hB : 0 < B)
    (L : ℕ) (hL : 2 ≤ L) (D : ℝ) (hD : 0 ≤ D) :
    ∃ H : ℝ, 0 < H ∧
    ∀ (g gb : Grid) (φ : ℝ → ℝ) (K Kb C Cb W Wb : Lattice → Lattice → ℝ)
      (A E α rate aW Bp : ℝ), g.L = L →
      GradStripInput g gb φ K Kb C Cb W Wb a B A E α rate aW BW Bp s →
      s ≤ aW →
      (∀ Y x, g.liftIndex x = Y → ∀ y, let v := shift g Y
        |C x y-Cb (x-v) (y-v)| ≤ D * gradCutWeight g.coarse Y * (1+stepNorm (x-y)) ∧
        |C y y-Cb (y-v) (y-v)| ≤ D * gradCutWeight g.coarse Y * (1+stepNorm (x-y))) →
      ∀ Y, |sigma g (planeFold g.fine W) (planeFold g.fine C)
        ((Periods.square g.coarse g.coarse).proj Y) +
        traceMean (planeFold gb.fine Wb) (planeFold gb.fine Cb)| ≤
        H * gradCutWeight g.coarse Y := by
  let t := min s a
  have ht : 0 < t := lt_min hs ha
  let M := B*(L:ℝ)^2
  have hM : 0 < M := by positivity
  let U := max (BW+1) M
  have hU : 0 < U := hM.trans_le (le_max_right _ _)
  obtain ⟨F,r,hF,hr,hfold⟩ := density_periodization ht hL hU
  obtain ⟨G,hG,hcompare⟩ := plane_density_difference ht (show 0 ≤ BW+1 by positivity) hM.le
  let N := (L:ℝ)⁻¹ ^ 2 * (L+1 : ℝ)^2
  let J := F+G*(BW+1)
  let I := F*((1+1/r)*Real.sqrt L)
  have hN : 0 ≤ N := by positivity
  have hJ : 0 < J := by positivity
  have hI : 0 < I := by positivity
  refine ⟨1+N*(2*I+G*(2+D)+2*J*Real.sqrt (2*L)), by positivity, ?_⟩
  intro g gb φ K Kb C Cb W Wb A E α rate aW Bp hgL hin hsW hcov Y
  have hin' := hin
  obtain ⟨-, he, hreg, hle, hg, hgb, ⟨hk, -⟩, -, -, -, hw, hwb, hww, hrow, -, -⟩ := hin'
  have hbL : gb.L = L := he.trans hgL
  have wt (x y : Lattice) : |W x y| ≤ (BW+1)*Real.exp (-t*stepNorm (x-y)) := by
    have h := GradStripFold.weight_decay hin x y
    rw [min_eq_left hsW] at h
    exact h.trans (by gcongr; exact min_le_left _ _)
  have wbt (x y : Lattice) : |Wb x y| ≤ (BW+1)*Real.exp (-t*stepNorm (x-y)) :=
    (GradStripFold.reference_decay hin x y).trans (mul_le_mul (by linarith)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg ((min_le_left _ _).trans hsW)) (Nat.cast_nonneg _)))
      (Real.exp_nonneg _) (by positivity))
  have covDecay (u v : Lattice) :
      |C u v| ≤ M * Real.exp (-t * stepNorm (u-v) / L) ∧
      |Cb u v| ≤ M * Real.exp (-t * stepNorm (u-v) / L) := by
    have h₁ := hg.2.2.2.2.2.1 u v
    have h₂ := hgb.2.2.2.2.2.1 u v
    rw [hgL] at h₁
    rw [hbL] at h₂
    exact ⟨h₁.trans (by dsimp [M]; gcongr; exact min_le_right _ _),
      h₂.trans (by dsimp [M]; gcongr; exact min_le_right _ _)⟩
  have csup {R : Lattice → Lattice → ℝ}
      (hR : ∀ u v, |R u v| ≤ M * Real.exp (-t * stepNorm (u-v) / L)) (u v : Lattice) :
      |R u v| ≤ M :=
    (hR u v).trans (mul_le_of_le_one_right hM.le (Real.exp_le_one_iff.mpr (by
      exact div_nonpos_of_nonpos_of_nonneg (by
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _))))
  have cw (u v : Lattice) : |C u v| ≤ M := csup (fun x y => (covDecay x y).1) u v
  have cbw (u v : Lattice) : |Cb u v| ≤ M := csup (fun x y => (covDecay x y).2) u v
  have df := hfold g hg.1 hgL W C hw hg.2.2.1
    (fun x y => (wt x y).trans (by dsimp [U]; gcongr; exact le_max_left _ _))
    (fun x y => (covDecay x y).1.trans (by dsimp [U]; gcongr; exact le_max_right _ _))
  have db := hfold gb hgb.1 hbL Wb Cb (fun x y v => hwb x y (gb.fine • v)) hgb.2.2.1
    (fun x y => (wbt x y).trans (by dsimp [U]; gcongr; exact le_max_left _ _))
    (fun x y => (covDecay x y).2.trans (by dsimp [U]; gcongr; exact le_max_right _ _))
  let f := density (planeFold g.fine W) (planeFold g.fine C)
  let b := density (planeFold gb.fine Wb) (planeFold gb.fine Cb)
  let p := gradCutWeight g.coarse Y
  let Tg := Periods.square g.fine g.fine
  let Tb := Periods.square gb.fine gb.fine
  have hp : 0 < p := cutWeight_pos _ _
  have rf (x : Lattice) : |f (Tg.proj x)-planeDensity W C x| ≤ I*p := by
    have h := period_error_le hg.1 (le_refl g.fine) hr Y
    rw [hgL] at h
    exact (df x).trans ((mul_le_mul_of_nonneg_left h hF.le).trans_eq (by dsimp [I,p]; ring))
  have rb (x : Lattice) : |b (Tb.proj x)-planeDensity Wb Cb x| ≤ I*p := by
    have h := period_error_le hg.1 hle hr Y
    rw [hgL] at h
    exact (db x).trans ((mul_le_mul_of_nonneg_left h hF.le).trans_eq (by dsimp [I,p]; ring))
  have hplane (x : Lattice) (hx : g.liftIndex x = Y) :
      |planeDensity W C x - planeDensity Wb Cb (x-shift g Y)| ≤ G*(2+D)*p := by
    rw [← plane_density_translate Wb Cb hwb x (shift g Y)]
    have hw' := GradStripMass.cutWeight_parent g hg.1 x Y
    rw [hx, sub_self, show stepNorm (0 : Lattice) = 0 by simp [stepNorm],
      Nat.cast_zero, add_zero] at hw'
    have h := hcompare W Wb C (fun u v => Cb (u-shift g Y) (v-shift g Y))
      x (2*p) (D*p) (by positivity) (by positivity)
      (fun y => (GradStripFold.weight_near hin x y).trans
        (mul_le_mul hw' (Real.exp_le_exp.mpr (by gcongr; exact min_le_left _ _))
          (Real.exp_nonneg _) (by positivity)))
      (wbt x) (fun u v => ⟨cw u v, cbw _ _⟩) (hcov Y x hx)
    exact h.trans_eq (by ring)
  have hout := reference_sigma gb φ Kb Cb Wb hgb hreg hk hwb (fun x y => (hww x y).2) hrow
    ((Periods.square gb.coarse gb.coarse).proj Y)
  change |sigma g (planeFold g.fine W) (planeFold g.fine C)
      ((Periods.square g.coarse g.coarse).proj Y) +
    traceMean (planeFold gb.fine Wb) (planeFold gb.fine Cb)| ≤ _
  have htrace : traceMean (planeFold gb.fine Wb) (planeFold gb.fine Cb) =
      -sigma gb (planeFold gb.fine Wb) (planeFold gb.fine Cb)
        ((Periods.square gb.coarse gb.coarse).proj Y) := by linarith
  rw [htrace, ← sub_eq_add_neg]
  by_cases hfar : g.L < cutDistance ((Periods.square g.coarse g.coarse).proj Y)
  · have htest (x : Lattice) (hx : g.liftIndex x = Y) :
        |f (Tg.proj x)-b (Tb.proj (x-shift g Y))| ≤ (2*I+G*(2+D))*p := by
      have h₁ := abs_sub_le (f (Tg.proj x)) (planeDensity W C x) (b (Tb.proj (x-shift g Y)))
      have h₂ := abs_sub_le (planeDensity W C x) (planeDensity Wb Cb (x-shift g Y))
        (b (Tb.proj (x-shift g Y)))
      rw [abs_sub_comm (planeDensity Wb Cb (x-shift g Y))] at h₂
      linarith [rf x, rb (x-shift g Y), hplane x hx]
    have hb := matched_block_sum hg.1 hgb.1 hreg he Y hfar f b
      (show 0 ≤ (2*I+G*(2+D))*p by positivity) htest
    rw [sigma_sum_density, sigma_sum_density, hgL, hbL, ← mul_sub, abs_mul,
      abs_of_nonneg (sq_nonneg _)]
    rw [hgL] at hb
    refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans ?_
    calc
      _ = N*(2*I+G*(2+D))*p := by dsimp [N]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hp.le
        linarith [mul_nonneg hN (show 0 ≤ 2*J*Real.sqrt (2*L) by positivity)]
  · have hbnd (V R : Lattice → Lattice → ℝ)
        (hV : ∀ x y, |V x y| ≤ (BW+1)*Real.exp (-t*stepNorm (x-y)))
        (hR : ∀ u v, |R u v| ≤ M) (x : Lattice) : |planeDensity V R x| ≤ G*(BW+1) := by
      have h := hcompare V (fun _ _ => 0) R R x (BW+1) 0 (by positivity) le_rfl
        (by simpa using hV x) (by intro y; simp; positivity)
        (fun u v => ⟨hR u v,hR u v⟩) (by simp)
      simpa [planeDensity] using h
    have hbd (x : g.X) : |f x| ≤ J := by
      let u := Tg.lift x
      have h₁ := df u
      rw [Tg.proj_lift] at h₁
      have h₂ := hbnd W C wt cw u
      have h₃ := abs_sub_le (f x) (planeDensity W C u) 0
      rw [sub_zero, sub_zero] at h₃
      have hdec : Real.exp (-r*g.fine/L) ≤ 1 := Real.exp_le_one_iff.mpr (by
        exact div_nonpos_of_nonpos_of_nonneg (by
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _))
      linarith [mul_le_of_le_one_right hF.le hdec]
    have hbd' (x : gb.X) : |b x| ≤ J := by
      let u := Tb.lift x
      have h₁ := db u
      rw [Tb.proj_lift] at h₁
      have h₂ := hbnd Wb Cb wbt cbw u
      have h₃ := abs_sub_le (b x) (planeDensity Wb Cb u) 0
      rw [sub_zero, sub_zero] at h₃
      have hdec : Real.exp (-r*gb.fine/L) ≤ 1 := Real.exp_le_one_iff.mpr (by
        exact div_nonpos_of_nonpos_of_nonneg (by
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _))
      linarith [mul_le_of_le_one_right hF.le hdec]
    have h₁ := sigma_abs_of_density_bound g hg.1 _ _ hJ.le hbd
      ((Periods.square g.coarse g.coarse).proj Y)
    have h₂ := sigma_abs_of_density_bound gb hgb.1 _ _ hJ.le hbd'
      ((Periods.square gb.coarse gb.coarse).proj Y)
    rw [hgL] at h₁
    rw [hbL] at h₂
    have hh := one_le_cutWeight (r := 0) (show 1 ≤ g.L by omega) Y (by
      simpa only [zero_add] using le_of_not_gt hfar)
    rw [hgL] at hh
    simp only [Nat.cast_zero, add_zero, mul_one] at hh
    refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
    have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*N*J by positivity)
    calc
      _ = 2*N*J := by dsimp [N]; ring
      _ ≤ (2*N*J)*(Real.sqrt (2*L)*p) := by
        simpa only [mul_one] using h
      _ ≤ _ := by
        have hpos : 0 ≤ N*(2*I+G*(2+D))*p := by positivity
        nlinarith only [hp.le,hpos]

end SigmaModel.GradStripSigma


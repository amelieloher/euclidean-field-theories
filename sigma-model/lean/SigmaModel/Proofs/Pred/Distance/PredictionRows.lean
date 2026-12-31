module

public import SigmaModel.Proofs.Pred.Distance.PredictionPath
public import SigmaModel.Proofs.Pred.Distance.PeriodFibres

/-! CutPredictionRows, P2:L3230–3236 and P2:L3242. -/

public section

namespace SigmaModel.Pred.Distance

open Compact

private theorem path_absorb {a : ℝ} (ha : 0 < a) {L : ℕ} (hL : 10 ≤ L) (d : ℕ) :
    (d : ℝ) * Real.exp (a * d / L) ≤ (8/a) * Real.exp (a/4 * d) := by
  have hLp : (0 : ℝ) < L := by positivity
  have hL' : (8 : ℝ) ≤ L := by exact_mod_cast (show 8 ≤ L by omega)
  have hdiv : a * d / L ≤ a/8 * d := by
    rw [div_le_iff₀ hLp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hL') (mul_nonneg ha.le (Nat.cast_nonneg d))]
  have hd : (d : ℝ) ≤ (8/a) * Real.exp (a/8 * d) := by
    have h := Real.add_one_le_exp (a/8 * d)
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith
  calc
    _ ≤ (8/a) * Real.exp (a/8 * d) * Real.exp (a/8 * d) := by
      exact mul_le_mul hd (Real.exp_le_exp.mpr hdiv) (Real.exp_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

private theorem row_pointwise_difference {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    {g : Grid} (hg : g.Legal) (hL : 10 ≤ g.L) {φ G}
    (hp : PlanePredictionBound g φ G a B) (z y Y : Lattice) :
    |g.liftP φ G y Y - g.liftP φ G z Y| ≤
      (B * Real.exp (2*a) * (8/a) / g.L) *
        Real.exp (a/4 * stepNorm (y-z)) *
        Real.exp (-a * stepNorm (g.liftIndex z-Y)) := by
  refine (prediction_path_difference hg ha hB hp z y Y).trans ?_
  rw [show 2*a + a*stepNorm (y-z)/g.L - a*stepNorm (g.liftIndex z-Y) =
    (2*a + a*stepNorm (y-z)/g.L) + (-a*stepNorm (g.liftIndex z-Y)) by ring,
    Real.exp_add, Real.exp_add]
  have hh := path_absorb ha hL (stepNorm (y-z))
  calc
    _ = (B * Real.exp (2*a) / g.L) *
        ((stepNorm (y-z) : ℝ) * Real.exp (a * stepNorm (y-z) / g.L)) *
        Real.exp (-a * stepNorm (g.liftIndex z-Y)) := by ring
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left hh (show 0 ≤ B * Real.exp (2*a) / g.L by positivity)
      have := mul_le_mul_of_nonneg_right this
        (Real.exp_nonneg (-a * stepNorm (g.liftIndex z-Y)))
      convert this using 1
      ring

end SigmaModel.Pred.Distance

namespace SigmaModel

open Compact SigmaModel.Pred SigmaModel.Pred.Distance

theorem CutPredictionRows.proof : CutPredictionRows.Stmt := by
  intro a B ha hB
  let s := a/4
  let S := ∑' v : Lattice, Real.exp (-(a-s) * stepNorm v)
  let D := B * Real.exp (2*a) * (8/a)
  have hs : 0 < s := by positivity
  have has : 0 < a-s := by dsimp [s]; linarith
  have hS : 0 ≤ S := tsum_nonneg fun _ => Real.exp_nonneg _
  refine ⟨s, B*S+D*S+1, hs, by dsimp [s]; linarith, by positivity, 10, le_rfl, ?_⟩
  intro g hg hL φ G hp _
  let p := g.liftP φ G
  have hval (x Y : Lattice) : |p x Y| ≤ B * Real.exp (-a * stepNorm (g.liftIndex x-Y)) := by
    have h := hp x Y 0
    exact le_trans (le_add_of_nonneg_right (by positivity)) h
  have hsup (x Y : Lattice) : |p x Y| ≤ B := by
    have hnon : (0 : ℝ) ≤ stepNorm (g.liftIndex x-Y) := by positivity
    exact (hval x Y).trans (mul_le_of_le_one_right hB.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hnon)))
  constructor
  · intro x
    obtain ⟨hE, hsum⟩ := exp_steps_translate has (g.liftIndex x)
    have hle (Y : Lattice) : Real.exp (s * stepNorm (g.liftIndex x-Y)) * |p x Y| ≤
        B * Real.exp (-(a-s) * stepNorm (g.liftIndex x-Y)) := by
      refine (mul_le_mul_of_nonneg_left (hval x Y) (Real.exp_nonneg _)).trans_eq ?_
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    have ht := (hE.mul_left B).of_nonneg_of_le (fun _ => by positivity) hle
    refine ⟨ht, (ht.tsum_le_tsum hle (hE.mul_left B)).trans ?_⟩
    rw [tsum_mul_left, hsum]
    change B*S ≤ B*S+D*S+1
    have hD : 0 ≤ D := by positivity
    nlinarith [mul_nonneg hD hS]
  intro z f hf hfexp
  let mass := ∑' y, |f y| * Real.exp (s * stepNorm (y-z))
  have hmass : 0 ≤ mass := tsum_nonneg fun y => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
  have hfa : Summable (fun y => |f y|) := hfexp.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun y => le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity)))
  have hfp (Y : Lattice) : Summable (fun y => f y * p y Y) := by
    apply Summable.of_abs
    apply (hfa.mul_right B).of_nonneg_of_le (fun _ => abs_nonneg _)
    intro y
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hsup y Y) (abs_nonneg _)
  have hcancel (Y : Lattice) : (∑' y, f y * p y Y) = ∑' y, f y * (p y Y-p z Y) := by
    simp_rw [mul_sub]
    rw [(hfp Y).tsum_sub (hf.summable.mul_right _), tsum_mul_right, hf.tsum_eq,
      zero_mul, sub_zero]
  have hdiff (Y : Lattice) :
      |∑' y, f y * p y Y| ≤ D/g.L * mass * Real.exp (-a * stepNorm (g.liftIndex z-Y)) := by
    let c := D/g.L * Real.exp (-a * stepNorm (g.liftIndex z-Y))
    have ht (y : Lattice) : |f y * (p y Y-p z Y)| ≤
        c * (|f y| * Real.exp (s * stepNorm (y-z))) := by
      rw [abs_mul]
      have h := row_pointwise_difference ha hB hg hL hp z y Y
      dsimp only [p] at *
      refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq ?_
      dsimp only [c, D, s]
      ring
    have hsum := (hfexp.mul_left c).of_nonneg_of_le (fun _ => abs_nonneg _) ht
    rw [hcancel]
    calc
      _ ≤ ∑' y, |f y * (p y Y-p z Y)| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun y => f y * (p y Y-p z Y))
            (by simpa only [Real.norm_eq_abs] using hsum)
      _ ≤ ∑' y, c * (|f y| * Real.exp (s * stepNorm (y-z))) :=
        hsum.tsum_le_tsum ht (hfexp.mul_left c)
      _ = _ := by rw [tsum_mul_left]; unfold c mass; ring
  refine ⟨hfp, ?_⟩
  obtain ⟨hE, hsum⟩ := exp_steps_translate has (g.liftIndex z)
  have hle (Y : Lattice) : Real.exp (s * stepNorm (g.liftIndex z-Y)) *
      |∑' y, f y * p y Y| ≤ D/g.L * mass *
        Real.exp (-(a-s) * stepNorm (g.liftIndex z-Y)) := by
    refine (mul_le_mul_of_nonneg_left (hdiff Y) (Real.exp_nonneg _)).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hsum' := (hE.mul_left (D/g.L*mass)).of_nonneg_of_le (fun _ => by positivity) hle
  refine ⟨hsum', (hsum'.tsum_le_tsum hle (hE.mul_left _)).trans ?_⟩
  rw [tsum_mul_left, hsum]
  change D/g.L*mass*S ≤ (B*S+D*S+1)/g.L*mass
  calc
    _ = D*S/g.L*mass := by ring
    _ ≤ _ := by
      gcongr
      nlinarith [mul_nonneg hB.le hS]

end SigmaModel

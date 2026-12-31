module

public import YMFlow.M456.Proofs.RootComparisons.MatPoint
public import YMFlow.M456.Proofs.RootComparisons.MatMeas
public import YMFlow.M456.Proofs.RootComparisons.LpLe
public import YMFlow.M456.Proofs.RootComparisons.TorusSum
public import YMFlow.Lib.Taylor.Taylor13

/-!
# x.rootcomparisons: (e.rootmatrix) in `L²`

The pointwise majorant of `MatPoint` with the transport bounded along its path in `Y_r` (`transport_path`),
the `L²` bound of the derivatives of `H_m - S_m` (`gapMaj_L2`), the `L⁶` bounds of the plaquettes and of the
links of `Y_r`.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open YMFlow YMFlow.M456 MeasureTheory
open scoped Matrix.Norms.Frobenius ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- (e.rootmatrix) in `L²`, with the bounds of the pieces as parameters. -/
theorem mat_L2 (hN : 0 < N) (hconj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V) (F : Flow K) (m : ℕ) (hm : F.Def m) [IsProbabilityMeasure (F.law m hm)]
    (hH : GaugeInv (F.energyAt m hm)) (hg : IsCk 6 (SmoothEnergy.gap F m hm) Finset.univ)
    (hcgm : ∀ V B, F.cgm m hm V B = vHess (F.energyAt m hm) V B) {cL CL : ℝ} (hCL : 0 ≤ CL)
    (hLM : ∀ (U : Field (Torus (F.side m)) (SU N)) (e : Link (Torus (F.side m))),
      ∑ f, matOpNorm (blockOf (formMat (vHess (F.S m hm) U) - F.βs m • F.Ktransported m U) e f) ≤
        CL + CL * F.βs m * ∑ p : Plaq (Torus (F.side m)),
          Real.exp (-(cL * (plaqVertDist e.1 p : ℝ))) * absSU (hol U p))
    (hβ1 : 1 ≤ F.βs m) {CE : ℝ} (hc : SmoothEnergy.CoordBody F m hm (lieBasis N) 2 CE)
    (z : Pt (Torus (F.side m))) {r : ℕ} (hL : 4 * r < ((F.side m : ℕ+) : ℕ)) {e e' : Link ℤ}
    (he : InBox r e) (he' : InBox r e') {B B' P0 k0 : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B') (hP0 : 0 ≤ P0)
    (hplaq : ∀ p, LpLe (F.law m hm) 6 (fun U => absSU (hol U p)) B)
    (hlink : ∀ f, InBox r f → LpLe (F.law m hm) 6 (fun U => absSU (rootedField z r U (linkAt z f))) B')
    (hper : |perKern (F.side m) (F.side m) (Kseq K.params m) (linkAt z e) (linkAt z e') - k0| ≤ P0) :
    LpLe (F.law m hm) 2 (fun U => matOpNorm (blockOf ((F.βs m)⁻¹ • formMat (F.cgm m hm (rootedField z r U)))
        (linkAt z e) (linkAt z e') - k0 • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)))
      ((F.βs m)⁻¹ * ((Fintype.card (LieIdx N) : ℝ) ^ 4 * |CE|) +
        (F.βs m)⁻¹ * (CL + CL * F.βs m * ((∑ p : Plaq (Torus (F.side m)),
          Real.exp (-(cL * (plaqVertDist (linkAt z e).1 p : ℝ)))) * B)) +
        (Fintype.card (LieIdx N) : ℝ) ^ 2 * (P0 + 2 * |k0| * Real.sqrt N *
          ((∑ k, ((e'.1 k - e.1 k).natAbs : ℝ)) * B'))) := by
  set α := F.βs m
  set n := (Fintype.card (LieIdx N) : ℝ)
  have hβ : 0 < α := by linarith
  have hα : 0 ≤ α⁻¹ := inv_nonneg.2 hβ.le
  have hp2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  obtain ⟨o, d, ho, hod, hsum, htr⟩ := transport_path (N := N) hL z he.1 he'.1
  set w : Plaq (Torus (F.side m)) → ℝ := fun p => Real.exp (-(cL * (plaqVertDist (linkAt z e).1 p : ℝ)))
  have hw : ∀ p, 0 ≤ w p := fun p => (Real.exp_pos _).le
  -- the pieces
  have T1 : LpLe (F.law m hm) 2 (gapMaj F m hm (linkAt z e) (linkAt z e')) (n ^ 4 * |CE|) :=
    gapMaj_L2 F m hm hβ1 hc (linkAt z e) (linkAt z e')
  have T1' := LpLe.const_mul (α⁻¹) hα T1
  have Sp : LpLe (F.law m hm) 2 (fun U => ∑ p, w p * absSU (hol U p)) (∑ p, w p * B) :=
    LpLe.fsum hp2 Finset.univ (fun p => mul_nonneg (hw p) hB) fun p _ =>
      LpLe.const_mul (w p) (hw p) (LpLe.exp_le (by norm_num) (hplaq p))
  have T2 : LpLe (F.law m hm) 2 (fun U => α⁻¹ * (CL + CL * α * ∑ p, w p * absSU (hol U p)))
      (α⁻¹ * (CL + CL * α * ((∑ p, w p) * B))) := by
    rw [Finset.sum_mul]
    refine LpLe.const_mul _ hα (LpLe.add hp2 hCL (by positivity)
      (LpLe.of_bound aestronglyMeasurable_const fun _ => by rw [abs_of_nonneg hCL]) ?_)
    exact LpLe.const_mul _ (by positivity) Sp
  have Sl : LpLe (F.law m hm) 2 (fun U => ∑ k : Dir, ∑ s ∈ Finset.range (d k).natAbs,
      absSU (rootedField z r U (linkAt z (segLink (pathPt o d k) k (d k) s))))
      (∑ k : Dir, ∑ _s ∈ Finset.range (d k).natAbs, B') :=
    LpLe.fsum hp2 Finset.univ (fun k => Finset.sum_nonneg fun _ _ => hB') fun k _ =>
      LpLe.fsum hp2 _ (fun _ => hB') fun s hs =>
        LpLe.exp_le (by norm_num) (hlink _ (segLink_inBox ho hod k (Finset.mem_range.1 hs)))
  have hcount : (∑ k : Dir, ∑ _s ∈ Finset.range (d k).natAbs, B') =
      (∑ k, ((e'.1 k - e.1 k).natAbs : ℝ)) * B' := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast hsum
  rw [hcount] at Sl
  have T3 : LpLe (F.law m hm) 2 (fun U => n ^ 2 * (P0 + 2 * |k0| * Real.sqrt N *
      ∑ k : Dir, ∑ s ∈ Finset.range (d k).natAbs,
        absSU (rootedField z r U (linkAt z (segLink (pathPt o d k) k (d k) s)))))
      (n ^ 2 * (P0 + 2 * |k0| * Real.sqrt N * ((∑ k, ((e'.1 k - e.1 k).natAbs : ℝ)) * B'))) :=
    LpLe.const_mul _ (by positivity) (LpLe.add hp2 hP0 (by positivity)
      (LpLe.of_bound aestronglyMeasurable_const fun _ => by rw [abs_of_nonneg hP0])
      (LpLe.const_mul _ (by positivity) Sl))
  have Tall := LpLe.add hp2 (by positivity) (by positivity) (LpLe.add hp2 (by positivity) (by positivity) T1' T2) T3
  refine LpLe.of_le (measurable_mat F m hm hg hcgm z r _ _ k0).aestronglyMeasurable (fun U => ?_) Tall
  rw [abs_of_nonneg (matOpNorm_nonneg _)]
  refine (mat_pointwise hN hconj F m hm hH hg hcgm hLM hβ z r U (linkAt z e) (linkAt z e') k0).trans ?_
  refine add_le_add (le_refl _) ?_
  refine mul_le_mul_of_nonneg_left (add_le_add hper ?_) (sq_nonneg _)
  rw [mul_assoc (2 * |k0|) (Real.sqrt N)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (htr (rootedField z r U)).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact YMFlow.Lib.Taylor.norm_sub_one_eq hN _

end YMFlow.M456.Proofs.RootComparisons

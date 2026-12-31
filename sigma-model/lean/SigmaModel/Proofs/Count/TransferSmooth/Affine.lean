module

public import SigmaModel.Proofs.Step.BulkTests.Proof
public import SigmaModel.Defs.Count.Remainder

/-! # Affine extraction in the weighted smooth norm (L7005–L7009, L7071). -/

public section

open scoped ENNReal

namespace SigmaModel.CountTransfer

private theorem coordinate_le_weight (μ : Fin 2) (x Y : Lattice) :
    |((x μ - Y μ : ℤ) : ℝ)| ≤ (1 + (Periods.plane.graphDist x Y : ℝ)) ^ 8 := by
  obtain ⟨z, hz, he⟩ := ObsLoads.graphDist_witness Periods.plane Y x
  change z = x - Y at hz
  subst z
  have hcoord : (x μ - Y μ).natAbs ≤ stepNorm (x - Y) := by
    fin_cases μ <;> simp [stepNorm]
  have hreal : |((x μ - Y μ : ℤ) : ℝ)| ≤ (stepNorm (x - Y) : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hcoord
  rw [ObsLoads.graphDist_symm Periods.plane x Y, ← he]
  exact hreal.trans ((le_add_of_nonneg_left zero_le_one).trans
    (by
      simpa only [pow_one] using (pow_le_pow_right₀
        (le_add_of_nonneg_right (Nat.cast_nonneg (stepNorm (x - Y)))) (show 1 ≤ 8 by decide))))

variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜]

/-- A single aligned affine test is bounded in the infimum jet norm. -/
theorem affine_le_jet {e v : Amb n} (h : IsFrame e v) {r : ℕ} {u : ℝ}
    (hr : 2 ≤ r) (hu : 0 < u) (μ : Fin 2) (Y : Lattice) (E : Finset (EdgeOf Lattice))
    (f : Config Lattice n → 𝕜)
    (hs : ContDiffAt ℝ 2 (fun t : ℝ => f fun x => tilt h (t * (x μ - Y μ : ℤ))) 0) :
    ENNReal.ofReal (u ^ 2 * ‖iteratedDeriv 2
      (fun t : ℝ => f fun x => tilt h (t * (x μ - Y μ : ℤ))) 0‖) ≤
      CountRemainder.jet Periods.plane r u Y E f := by
  unfold CountRemainder.jet
  refine le_iInf fun N => ENNReal.ofReal_le_ofReal ?_
  have hn := RawBulkTests.angleLine_second_le
    (T := Periods.plane) (r := r) (o := Y) (E := E) (f := f) (N := N.val)
    h hr hu (fun x => ((x μ - Y μ : ℤ) : ℝ))
    (fun x => coordinate_le_weight μ x Y) N.property hs
  rw [mul_comm]
  exact (le_div_iff₀ (sq_pos_of_pos hu)).mp hn

/-- The difference of two aligned affine sums is bounded by the weighted raw norm. -/
theorem affine_sum_sub_le {e v : Amb n} (h : IsFrame e v) {r r' M : ℕ} {u p A B : ℝ}
    (hr : 2 ≤ r) (hr' : 2 ≤ r') (hu : 0 < u) (hp : 0 ≤ p)
    {F G : TermFamily 𝕜 n Lattice}
    (hF : F.IsRegular Periods.plane r M u p A)
    (hG : G.IsRegular Periods.plane r M u p B)
    (μ : Fin 2) (Y : Lattice) :
    let slope (F : TermFamily 𝕜 n Lattice) (k : Finset Lattice × Finset (EdgeOf Lattice)) :=
      iteratedDeriv 2 (fun t : ℝ => F Y k.1 k.2 fun x => tilt h (t * (x μ - Y μ : ℤ))) 0
    ENNReal.ofReal (u ^ 2 * ‖(∑' k, slope F k) - ∑' k, slope G k‖) ≤
      CountRemainder.smoothNorm Periods.plane r' M u p (F - G) := by
  intro slope
  have hs (K : TermFamily 𝕜 n Lattice) (N : ℝ)
      (hK : K.IsRegular Periods.plane r M u p N)
      (k : Finset Lattice × Finset (EdgeOf Lattice)) :
      ContDiffAt ℝ 2 (fun t : ℝ => K Y k.1 k.2 fun x => tilt h (t * (x μ - Y μ : ℤ))) 0 := by
    have hq : ∀ f ∈ k.2, ‖Periods.plane.diff (fun _ => tilt h 0) f‖ < 4 * u := by
      intro f hf
      simpa [Periods.diff] using (show 0 < 4 * u by positivity)
    have hh := RawBulkTests.angleLine_contDiffAt (r := r) (f := K Y k.1 k.2)
      h (fun x => ((x μ - Y μ : ℤ) : ℝ)) (hK.smooth Y k.1 k.2 _ hq 1)
    exact hh.of_le (by exact_mod_cast hr)
  have hsum (K : TermFamily 𝕜 n Lattice) (N : ℝ)
      (hK : K.IsRegular Periods.plane r M u p N) : Summable (fun k => ‖slope K k‖) := by
    obtain ⟨b, hb, hbudget⟩ := hK.bound
    have hb0 (k : Finset Lattice × Finset (EdgeOf Lattice)) : 0 ≤ b Y k.1 k.2 := by
      have hv := LogSmooth.jet_value (hb Y k.1 k.2) hu (fun _ => tilt h 0) (by
        intro f hf
        simpa [Periods.diff] using (show 0 < 4 * u by positivity))
      exact (norm_nonneg _).trans hv
    have hbs : Summable (fun k : Finset Lattice × Finset (EdgeOf Lattice) => b Y k.1 k.2) := by
      refine summable_of_sum_le hb0 (c := N) fun S => ?_
      refine (Finset.sum_le_sum fun k _ => ?_).trans (hbudget Y S)
      exact le_mul_of_one_le_left (hb0 k) (Real.one_le_exp (by positivity))
    refine (hbs.div_const (u ^ 2)).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    exact RawBulkTests.angleLine_second_le (T := Periods.plane)
      (f := K Y k.1 k.2) (o := Y) (E := k.2) h hr hu
      (fun x => ((x μ - Y μ : ℤ) : ℝ)) (fun x => coordinate_le_weight μ x Y)
      (hb Y k.1 k.2) (hs K N hK k)
  have hsub (k : Finset Lattice × Finset (EdgeOf Lattice)) :
      slope (F - G) k = slope F k - slope G k := by
    exact iteratedDeriv_sub (hs F A hF k) (hs G B hG k)
  have hsf := hsum F A hF
  have hsg := hsum G B hG
  have hd : Summable (fun k => ‖slope F k - slope G k‖) :=
    (hsf.add hsg).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_sub_le _ _)
  rw [← hsf.of_norm.tsum_sub hsg.of_norm]
  calc
    _ ≤ ENNReal.ofReal (u ^ 2 * ∑' k, ‖slope F k - slope G k‖) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hd) (sq_nonneg u))
    _ = ∑' k, ENNReal.ofReal (u ^ 2 * ‖slope F k - slope G k‖) := by
      rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hd.mul_left _)]
    _ ≤ ∑' k : Finset Lattice × Finset (EdgeOf Lattice),
        ENNReal.ofReal (Real.exp (p * Periods.plane.load M k.1)) *
          CountRemainder.jet Periods.plane r' u Y k.2 ((F - G) Y k.1 k.2) := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [← hsub k]
      refine (affine_le_jet h hr' hu μ Y k.2 _ ((hs F A hF k).sub (hs G B hG k))).trans ?_
      exact le_mul_of_one_le_left (by positivity) (by
        exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by positivity)))
    _ ≤ _ := by
      unfold CountRemainder.smoothNorm
      exact le_iSup (fun o => ∑' k : Finset Lattice × Finset (EdgeOf Lattice),
        ENNReal.ofReal (Real.exp (p * Periods.plane.load M k.1)) *
          CountRemainder.jet Periods.plane r' u o k.2 ((F - G) o k.1 k.2)) Y

end SigmaModel.CountTransfer

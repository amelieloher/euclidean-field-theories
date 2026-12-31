module

public import SigmaModel.Proofs.Cal.Trace.Starts
public import SigmaModel.Proofs.Cal.Trace.Moments

/-!
# Applying the scalar and bond inputs in CalTrace, P2:L5147,L5153
-/

public section

namespace SigmaModel.CalTrace

open MeasureTheory ProbabilityTheory Cal Compact Stiff
open scoped ENNReal NNReal

noncomputable section

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules} {E : Reference D true}

theorem readout_moment {i w : Fin (s.J+1)} (hiw : i ≤ w) (hb : 0 < D.b i.val)
    {V : Level s true w} {p : ℝ≥0} {K : ℝ}
    (hX : fieldLpLe (E.givenV w V) p (fun z x => z.X hs i x)
      (K * (D.b (min i.val w.val : ℕ)) ^ spinNu s.n 1)) (x : s.LevelSite true i) :
    MemLp (fun z => readout D i x z.q) (p : ℝ≥0∞) (E.givenV w V) ∧
      euclidLp (E.givenV w V) p (fun z => readout D i x z.q) ≤ K := by
  obtain ⟨hm, he⟩ := hX x
  have hiw' : i.val ≤ w.val := hiw
  rw [min_eq_left hiw'] at he
  let b := D.b i.val
  have hpos := Real.rpow_pos_of_pos hb (-spinNu s.n 1)
  refine ⟨hm.const_smul (b ^ (-spinNu s.n 1)), ?_⟩
  have heq : (fun z : Run s true => readout D i x z.q) =
      b^(-spinNu s.n 1) • (fun z => z.X hs i x) := rfl
  rw [heq, CalScalarLong.euclidLp_const_smul, abs_of_pos hpos]
  calc
    _ ≤ b ^ (-spinNu s.n 1) * (K * b ^ spinNu s.n 1) :=
      mul_le_mul_of_nonneg_left he hpos.le
    _ = K := by
      rw [mul_comm K, ← mul_assoc, ← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero, one_mul]

theorem constant_readout_close (hE : E.Valid r) {i w : Fin (s.J+1)} (hiw : i ≤ w)
    (x : s.LevelSite true i) (e : Sph s.n) (he : (fun _ => e) ∈ levelSupport D r.t true w)
    {K B : ℝ}
    (hU : fieldLpLe (E.givenV w (fun _ => e)) 2
      (fun z y => z.U D i y - (z.v i y : Amb s.n)) K)
    (hstep : ∀ k : Fin s.J, i ≤ k.castSucc → k.succ ≤ w →
      fieldLpLe (E.givenV w (fun _ => e)) 2 (fun z (y : (s.grid hs true k).X) =>
        (z.v k.castSucc y : Amb s.n) - (z.v k.succ ((s.grid hs true k).index y) : Amb s.n)) B) :
    MemLp (fun z => readout D i x z.q - (e : Amb s.n)) 2 (E.givenV w (fun _ => e)) ∧
    euclidLp (E.givenV w (fun _ => e)) 2 (fun z => readout D i x z.q - (e : Amb s.n)) ≤
      K + (w.val-i.val : ℕ)*B := by
  have hpath := path_spin_bound (p := 2) (by norm_num) hiw x hstep
  have hpoint := hU x
  have hae : (fun z => readout D i x z.q - (e : Amb s.n)) =ᵐ[E.givenV w (fun _ => e)]
      (fun z => z.U D i x - (z.v i x : Amb s.n)) +
      (fun z => (z.v i x : Amb s.n) - (z.v w (Cal.ancestor s true i w x) : Amb s.n)) := by
    filter_upwards [CalScalarBump.givenV_ae hE w _ he] with z hz
    simp only [Pi.add_apply, hz.1]
    change z.U D i x - (e : Amb s.n) = _
    abel
  refine ⟨(hpoint.1.add hpath.1).ae_eq hae.symm, ?_⟩
  simp only [euclidLp, eLpNorm_congr_ae hae]
  exact (CalScalarLong.euclidLp_add_le (by norm_num) hpoint.1 hpath.1).trans
    (add_le_add hpoint.2 hpath.2)

/-- A power envelope of a finite family of readouts keeps the uniform moment constants. -/
theorem readout_envelope_sum {I : Type*} {i : Fin (s.J+1)} (S : Finset I)
    (x : I → s.LevelSite true i)
    {w : Fin (s.J+1)} {V : Level s true w} (hE : E.Valid r)
    {p : ℝ≥0} (hp : 1 ≤ p) {K : ℝ} {d : ℕ} (hd : 0 < d)
    (hmom : ∀ j ∈ S, MemLp (fun z => readout D i (x j) z.q) (↑(p*d) : ℝ≥0∞) (E.givenV w V) ∧
      euclidLp (E.givenV w V) (p*d) (fun z => readout D i (x j) z.q) ≤ K) :
    MemLp (fun z => ∑ j ∈ S, (1+‖readout D i (x j) z.q‖)^d) (p : ℝ≥0∞) (E.givenV w V) ∧
      euclidLp (E.givenV w V) p (fun z => ∑ j ∈ S, (1+‖readout D i (x j) z.q‖)^d) ≤
        S.card * (1+K)^d := by
  have := CalScalarBump.givenV_prob hE w V
  have h j hj := norm_envelope_moment hd hp (hmom j hj).1 (hmom j hj).2
  refine ⟨memLp_finsetSum S (fun j hj => (h j hj).1), ?_⟩
  refine (GaussianFreeEnergy.euclidLp_sum_le' hp S _ (fun j hj => (h j hj).1)).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (fun j hj => (h j hj).2)

end
end SigmaModel.CalTrace

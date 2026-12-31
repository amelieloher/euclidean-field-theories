module

public import SigmaModel.Proofs.Drift.FiniteSide.Hessian
public import SigmaModel.Proofs.Drift.FiniteSide.Rotations

/-!
# The smooth-term jets in `DriftFiniteSide`

At L2668–L2669 the bound is the rotation-jet budget tested at two individual
sites. The two factors of the short-bond threshold rescale the derivatives.
-/

public section

namespace SigmaModel.DriftFiniteSide

open ObsJets
open scoped Matrix

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}

/-- One smooth term restricted to configurations in the angle coordinates. -/
@[expose] noncomputable def termAngles (f : Config G n → ℝ) {e v : Amb n} (h : IsFrame e v)
    (a : G → ℝ) : ℝ :=
  f (fun x => tilt h (a x))

theorem termAngles_smooth {T : Periods G} {F : TermFamily ℝ n G} {r M : ℕ} {u s δ : ℝ}
    (hF : F.IsRegular T r M u s δ) (hu : 0 < u)
    (o : G) (P : Finset G) (X : Finset (EdgeOf G)) {e v : Amb n} (h : IsFrame e v) :
    ContDiffAt ℝ r (termAngles (F o P X) h) 0 := by
  classical
  let m := Fintype.card G
  let E : G ≃ Fin m := Fintype.equivFin G
  let D : (G → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (E.symm i)
  let a (i : Fin m) (x : G) : ℝ := if E x = i then 1 else 0
  let A : Fin m → G → Skew n :=
    fun i x => a i x • matrixOfSkew (Bg.spinGenerator e v) (frame_generator h).1
  have hshort (f : EdgeOf G) : ‖T.diff (fun _ => tilt h 0) f‖ < 4 * u := by
    simpa [Periods.diff] using (show 0 < 4 * u by positivity)
  have h0 := hF.smooth o P X _ (fun f _ => hshort f) m A
  have hD : ContDiffAt ℝ r (fun z => F o P X (rotateSpins A z fun _ => tilt h 0)) (D 0) := by
    rwa [map_zero]
  have he (z : G → ℝ) (x : G) : (∑ i, D z i * a i x) = z x := by
    simp [D, a, mul_ite]
  have hh := hD.comp 0 D.contDiff.contDiffAt
  convert hh using 1
  funext z
  simp only [Function.comp_apply, termAngles, A, rotateSpins_angles h, he]

omit [Fintype G] in
private theorem scaled_generator_bound {T : Periods G} {u : ℝ} (hu : 0 ≤ u)
    {e v : Amb n} (h : IsFrame e v) (r : ℝ) (hr : |r| ≤ u) (x o : G) (p : Amb n) :
    ‖Matrix.toEuclideanLin
      ((r • matrixOfSkew (Bg.spinGenerator e v) (frame_generator h).1 : Skew n) :
        Matrix (Fin n) (Fin n) ℝ) p‖ ≤ u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖p‖ := by
  rw [← matrixEnd_apply, Submodule.coe_smul_of_tower, map_smul, smul_apply,
    matrixEnd_matrixOfSkew, norm_smul, Real.norm_eq_abs]
  have hnorm := (Bg.spinGenerator e v).le_opNorm p
  rw [(frame_generator h).2.2.2, one_mul] at hnorm
  have hpow : 1 ≤ (1 + (T.graphDist x o : ℝ)) ^ 8 := one_le_pow₀
    (le_add_of_nonneg_right (Nat.cast_nonneg _))
  exact (mul_le_mul hr hnorm (norm_nonneg _) hu).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hu hpow) (norm_nonneg _))

open Classical in
theorem termAngles_hessian_bound {T : Periods G} {F : TermFamily ℝ n G}
    {M : ℕ} {u s δ N : ℝ} (hF : F.IsRegular T 8 M u s δ) (hu : 0 < u)
    (o : G) (P : Finset G) (X : Finset (EdgeOf G)) {e v : Amb n} (h : IsFrame e v)
    (hN : T.JetLe 8 u o X (F o P X) N) (y z : G) :
    |angleHessian (termAngles (F o P X) h) (Pi.single y 1) (Pi.single z 1)| ≤ N / u ^ 2 := by
  obtain ⟨b, hb, hj⟩ := hN
  let f := termAngles (F o P X) h
  let a (i : Fin 2) (x : G) := u * (Pi.single (if i = 0 then y else z) 1 : G → ℝ) x
  let A : Fin 2 → G → Skew n :=
    fun i x => a i x • matrixOfSkew (Bg.spinGenerator e v) (frame_generator h).1
  let g (t : Fin 2 → ℝ) := F o P X (rotateSpins A t (fun _ => tilt h 0))
  have hs (f : EdgeOf G) : ‖T.diff (fun _ => tilt h 0) f‖ < 4 * u := by
    simpa [Periods.diff] using (show 0 < 4 * u by positivity)
  have hpos (k : ℕ) (hk : k ≤ 8) : 0 ≤ b k := by
    refine (norm_nonneg _).trans (hj k hk _ (fun f _ => hs f) 0 (fun _ _ _ => ?_))
    simp only [Pi.zero_apply, Submodule.coe_zero, map_zero, LinearMap.zero_apply, norm_zero]
    positivity
  have hA (i : Fin 2) (x : G) (p : Amb n) : ‖Matrix.toEuclideanLin
      (A i x : Matrix (Fin n) (Fin n) ℝ) p‖ ≤ u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖p‖ := by
    refine scaled_generator_bound hu.le h (a i x) ?_ x o p
    dsimp only [a]
    rw [Pi.single_apply]
    by_cases hx : x = (if i = 0 then y else z)
    · rw [ite_eq_left hx, mul_one, abs_of_pos hu]
    · rw [ite_eq_right hx, mul_zero, abs_zero]
      exact hu.le
  have hg : ContDiffAt ℝ 2 g 0 :=
    (hF.smooth o P X _ (fun f _ => hs f) 2 A).of_le (by norm_num)
  have hf : ContDiffAt ℝ 2 f 0 := (termAngles_smooth hF hu o P X h).of_le (by norm_num)
  have hjet := hj 2 (by omega) _ (fun f _ => hs f) A hA
  change ‖iteratedFDeriv ℝ 2 g 0 (fun j => Pi.single j 1)‖ ≤ b 2 at hjet
  rw [iteratedFDeriv_two_apply] at hjet
  change ‖angleHessian g (Pi.single 0 1) (Pi.single 1 1)‖ ≤ b 2 at hjet
  rw [← mixed_deriv_eq_angleHessian hg] at hjet
  have he (s t : ℝ) :
      g (s • Pi.single 0 1 + t • Pi.single 1 1) =
        f (s • (u • Pi.single y 1) + t • (u • Pi.single z 1)) := by
    simp only [g, A, rotateSpins_angles h, f, termAngles]
    congr 1
    funext x
    congr 1
    simp [a, Fin.sum_univ_two, Pi.single_apply]
  simp only [he, mixed_deriv_eq_angleHessian hf, map_smul, smul_apply,
    smul_eq_mul, Real.norm_eq_abs] at hjet
  rw [← mul_assoc, ← pow_two, abs_mul, abs_of_pos (pow_pos hu 2)] at hjet
  have hb₂ := (Finset.single_le_sum
    (fun k hk => hpos k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    (by decide : 2 ∈ Finset.range (8 + 1))).trans hb
  exact (le_div_iff₀ (pow_pos hu 2)).mpr (by simpa only [mul_comm] using hjet.trans hb₂)

omit [Fintype G] in
theorem termAngles_shift {T : Periods G} {F : TermFamily ℝ n G} {r M : ℕ} {u s δ : ℝ}
    (hF : F.IsRegular T r M u s δ) (o : G) (P : Finset G) (X : Finset (EdgeOf G))
    {e v : Amb n} (h : IsFrame e v) (a : G → ℝ) (t : ℝ) :
    termAngles (F o P X) h (a + t • (fun _ => 1)) = termAngles (F o P X) h a := by
  let R := Bg.rotationExpIso (Bg.spinGenerator e v) (frame_generator h).1 t
  have he : (fun x => tilt h ((a + t • (fun _ => 1) : G → ℝ) x)) =
      rotConfig R (fun x => tilt h (a x)) := by
    funext x
    apply Subtype.ext
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, rotConfig, rotSpin, R] using
      (tilt_add_rotate h (a x) t).symm
  unfold termAngles
  rw [he, hF.invariant]

open Classical in
omit [Fintype G] in
theorem termAngles_shift_outside {T : Periods G} {F : TermFamily ℝ n G} {r M : ℕ} {u s δ : ℝ}
    (hF : F.IsRegular T r M u s δ) (o : G) (P : Finset G) (X : Finset (EdgeOf G))
    (x : G) (hx : x ∉ T.sites X) {e v : Amb n} (h : IsFrame e v)
    (a : G → ℝ) (t : ℝ) :
    termAngles (F o P X) h (a + t • Pi.single x 1) = termAngles (F o P X) h a := by
  apply hF.isLocal o P X
  intro y hy
  have hyx : y ≠ x := fun eq => hx (eq ▸ hy)
  simp [hyx]

end SigmaModel.DriftFiniteSide

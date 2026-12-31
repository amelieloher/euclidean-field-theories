module

public import SigmaModel.Proofs.Tools.JetLe.Transport
public import SigmaModel.Proofs.Tools.SpinJet.Relative

/-! Graph-weighted jets from uniform rotation jets (L1074–L1078, L2086–L2089). -/

public section

namespace SigmaModel.Tools

open ObsJets ExpLogTuples

/-- Uniform rotation jets on a finite read set imply anchored jets, with the cost of the
largest generator weight on that set. -/
theorem jetLe_of_local_jetAt {G : Type} [AddCommGroup G] {n r : ℕ}
    {𝕜 : Type} [RCLike 𝕜] (T : Periods G) {u B K : ℝ} {o : G}
    {E : Finset (EdgeOf G)} {f : Config G n → 𝕜}
    (hu : 0 ≤ u) (hK : 1 ≤ K)
    (hread : ∀ x ∈ T.sites E, (1 + (T.graphDist x o : ℝ)) ^ 8 ≤ K)
    (hl : DependsOn f (T.sites E : Set G))
    (hjet : ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → JetAt r u f q B)
    (hB : 0 ≤ B) :
    T.JetLe r u o E f ((r + 1 : ℝ) * K ^ r * B) := by
  classical
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  refine ⟨fun _ => K ^ r * B, ?_, ?_⟩
  · simp [mul_assoc]
  intro m hm q hq A hA
  let D : Fin m → G → Skew n := fun j x =>
    if x ∈ T.sites E then K⁻¹ • A j x else 0
  have hD : ∀ j x v, ‖Matrix.toEuclideanLin (D j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * ‖v‖ := by
    intro j x v
    by_cases hx : x ∈ T.sites E
    · simp only [D, hx, ite_true, Submodule.coe_smul, map_smul, LinearMap.smul_apply,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hK0.le)]
      calc
        _ ≤ K⁻¹ * (u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖) :=
          mul_le_mul_of_nonneg_left (hA j x v) (by positivity)
        _ ≤ K⁻¹ * (u * K * ‖v‖) := by gcongr; exact hread x hx
        _ = _ := by field_simp
    · simp [D, hx, mul_nonneg hu (norm_nonneg v)]
  have he : (fun z => f (rotateSpins D (K • z) q)) =
      fun z => f (rotateSpins A z q) := by
    funext z
    rw [← rotate_scale]
    apply hl
    intro x hx
    have hx' : x ∈ T.sites E := hx
    unfold rotateSpins
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp [D, hx', smul_smul, hK0.ne']
  rw [← he, iterated_smul_precomp K (((hjet q hq).1 m D).of_le (by exact_mod_cast hm)),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hK0.le _)]
  exact (mul_le_mul_of_nonneg_left ((hjet q hq).2 m hm D hD) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hm) hB)

end SigmaModel.Tools

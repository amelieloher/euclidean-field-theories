module

public import SigmaModel.Proofs.Exp.Energy.KernelAction

/-! The exact adjoint and isometry identities for EnergyLowerAt (L1262–L1266). -/

public section

namespace SigmaModel.EnergyLowerAt

open ObsFold

variable {I J H H' : Type}

theorem rowAbs_of_absBound {K : I → J → ℝ} (h : AbsBound K) :
    ∃ r, 0 ≤ r ∧ RowAbs K r := by
  obtain ⟨r, c, hr, -, h⟩ := h
  refine ⟨r, hr, ?_⟩
  intro i
  simpa only [zero_mul, Real.exp_zero, one_mul] using h.1 i

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem exact_isometry_action_two {M : I → J → ℝ} {N : H → J → ℝ}
    (hM : AbsBound M) (hN : AbsBound N)
    (hex : ∀ i j, kerMul (kerT M) M i j + kerMul (kerT N) N i j = kerOne i j)
    (v : J → V) {b : ℝ} (hb : 0 ≤ b) (hv : ∀ j, ‖v j‖ ≤ b) (i : J) :
    act (kerT M) (act M v) i + act (kerT N) (act N v) i = v i := by
  obtain ⟨a, -, h₁⟩ := rowAbs_of_absBound hM
  obtain ⟨b₁, -, h₂⟩ := rowAbs_of_absBound hN
  obtain ⟨a', -, h₁'⟩ := rowAbs_of_absBound hM.transpose
  obtain ⟨b', -, h₂'⟩ := rowAbs_of_absBound hN.transpose
  obtain ⟨p, -, hp⟩ := rowAbs_of_absBound (hM.transpose.mul hM).2
  obtain ⟨q, -, hq⟩ := rowAbs_of_absBound (hN.transpose.mul hN).2
  rw [← act_comp h₁' h₁ hv hb, ← act_comp h₂' h₂ hv hb, ← act_kernel_add hp hq hv]
  have he : (fun i j => kerMul (kerT M) M i j + kerMul (kerT N) N i j) = kerOne :=
    funext fun i => funext (hex i)
  rw [he, act_one]

theorem act_diff_bound {K L : I → J → ℝ} {v w : J → V} {r r' t a b : ℝ}
    (hK : RowAbs K r) (hL : RowAbs L r')
    (hD : RowAbs (fun i j => K i j - L i j) t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : ∀ j, ‖v j‖ ≤ a) (hw : ∀ j, ‖w j‖ ≤ a)
    (hd : ∀ j, ‖v j - w j‖ ≤ b) (i : I) :
    ‖act K v i - act L w i‖ ≤ t * a + r' * b := by
  have he : act K v i - act L w i =
      act (fun i j => K i j - L i j) v i + act L (fun j => v j - w j) i := by
    rw [act_kernel_sub hK hL hv, act_field_sub hL hv hw]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (act_bound hD ha hv i) (act_bound hL hb hd i))

theorem act_sum_row {K : I ⊕ H → J → ℝ} {v : I ⊕ H → V} {r b : ℝ}
    (hK : RowAbs (kerT K) r) (hv : ∀ j, ‖v j‖ ≤ b) (i : J) :
    act (kerT K) v i = act (fun i j => K (.inl j) i) (fun j => v (.inl j)) i +
      act (fun i j => K (.inr j) i) (fun j => v (.inr j)) i := by
  let f : I ⊕ H → V := fun j => K j i • v j
  have hf : Summable f := (act_summable hK hv i).of_norm
  change (∑' j, f j) = (∑' j, f (.inl j)) + ∑' j, f (.inr j)
  have h₁ : Summable (fun j : I => f (.inl j)) := hf.comp_injective Sum.inl_injective
  have h₂ : Summable (fun j : H => f (.inr j)) := hf.comp_injective Sum.inr_injective
  exact h₁.tsum_sum h₂

end SigmaModel.EnergyLowerAt

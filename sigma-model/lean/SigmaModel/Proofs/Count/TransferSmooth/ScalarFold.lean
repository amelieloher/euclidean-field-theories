module

public import SigmaModel.Proofs.Count.TransferSmooth.Grouping
public import SigmaModel.Proofs.Spin.Rough.Lift
public import SigmaModel.Proofs.Tools.JetLe.Algebra

/-! # Fold the scalar coefficients of affine counterterms (L7005–L7015, L7071). -/

public section

namespace SigmaModel.CountTransfer

open Classical

variable {G : Type} [AddCommGroup G] {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

private abbrev Key (G : Type) := Finset G × Finset (EdgeOf G)

private noncomputable def keyProj (T : Periods G) (k : Key Lattice) : Key G :=
  (k.1.image T.proj, k.2.image T.projEdge)

/-- Absolute weighted budgets of scalar coefficients are preserved by projection. -/
theorem scalar_fold_budget (T : Periods G) {M : ℕ} {p B : ℝ} (hM : 0 < M) (hp : 0 ≤ p)
    (c : Lattice → Finset Lattice → Finset (EdgeOf Lattice) → 𝕜)
    (N : Lattice → Finset Lattice → Finset (EdgeOf Lattice) → ℝ)
    (hN : ∀ Y P E, ‖c Y P E‖ ≤ N Y P E)
    (hB : ∀ Y (S : Finset (Finset Lattice × Finset (EdgeOf Lattice))),
      ∑ k ∈ S, Real.exp (p * Periods.plane.load M k.1) * N Y k.1 k.2 ≤ B) :
    ∃ b : G → Finset G → Finset (EdgeOf G) → ℝ,
      (∀ Y P E, Summable (fun k : {k : Finset Lattice × Finset (EdgeOf Lattice) //
        k.1.image T.proj = P ∧ k.2.image T.projEdge = E} => ‖c (T.lift Y) k.val.1 k.val.2‖) ∧
        ‖∑' k : {k : Finset Lattice × Finset (EdgeOf Lattice) //
          k.1.image T.proj = P ∧ k.2.image T.projEdge = E},
          c (T.lift Y) k.val.1 k.val.2‖ ≤ b Y P E) ∧
      ∀ Y (S : Finset (Finset G × Finset (EdgeOf G))),
        ∑ k ∈ S, Real.exp (p * T.load M k.1) * b Y k.1 k.2 ≤ B := by
  let a (Y : G) (k : Key Lattice) := N (T.lift Y) k.1 k.2
  have ha0 (Y : G) (k : Key Lattice) : 0 ≤ a Y k := (norm_nonneg _).trans (hN _ _ _)
  have ha (Y : G) (S : Finset (Key Lattice)) :
      ∑ k ∈ S, Real.exp (p * T.load M (keyProj T k).1) * a Y k ≤ B := by
    refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hp)) (ha0 Y k)).trans (hB (T.lift Y) S)
    exact_mod_cast SpinRough.load_proj_le T hM k.1
  obtain h := grouped_budget hp (fun (_ : G) => keyProj T) a ha0 ha
  let b (Y : G) (k : Key G) := ∑' i : Key Lattice, if keyProj T i = k then a Y i else 0
  refine ⟨fun Y P E => b Y (P, E), ?_, fun Y => (h Y).2⟩
  intro Y P E
  let F := {k : Key Lattice // k.1.image T.proj = P ∧ k.2.image T.projEdge = E}
  let e₀ : F ≃ {i : Key Lattice // keyProj T i = (P, E)} :=
    Equiv.subtypeEquivRight fun k => by simp [keyProj, Prod.ext_iff]
  have hb : Summable (fun k : F => a Y k.val) := (h Y).1.subtype _
  have hc : Summable (fun k : F => ‖c (T.lift Y) k.val.1 k.val.2‖) :=
    hb.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hN _ _ _)
  refine ⟨hc, (norm_tsum_le_tsum_norm hc).trans ?_⟩
  refine (hc.tsum_le_tsum (fun k => hN _ _ _) hb).trans_eq ?_
  change (∑' i : F, a Y i.val) = b Y (P, E)
  have he := e₀.tsum_eq (fun i => a Y i.val)
  change (∑' i : F, a Y i.val) = ∑' i : {i // keyProj T i = (P, E)}, a Y i.val at he
  rw [he]
  change _ = ∑' i : Key Lattice, if keyProj T i = (P, E) then a Y i else 0
  have hi : ({i | keyProj T i = (P, E)} : Set (Key Lattice)).indicator (a Y) =
      fun i => if keyProj T i = (P, E) then a Y i else 0 := by
    funext i
    simp [Set.indicator]
  rw [← hi, ← tsum_subtype (s := {i | keyProj T i = (P, E)})]
  rfl

end SigmaModel.CountTransfer



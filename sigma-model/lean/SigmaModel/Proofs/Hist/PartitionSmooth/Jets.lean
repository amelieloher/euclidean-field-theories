module

public import SigmaModel.Proofs.Tools.Jet.Integral

/-!
# Jet bounds which are uniform in an index

General facts used for `HistoryPartitionSmooth` (P2:L1815, L1878): bounds of every order
which are uniform over a family of functions, on sets which may depend on the index. They are
closed under products, compositions, exponentials and finitely many components.
-/

@[expose] public section

namespace SigmaModel.HistoryPartitionSmooth

open Set Filter LiftFlatScore
open scoped Topology

variable {ι κ E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Every jet of `f i` at the points of `S i` is bounded uniformly in `i`. -/
def UniformJets (S : ι → Set E) (f : ι → E → F) : Prop :=
  ∀ r : ℕ, ∃ B : ℝ, ∀ i, ∀ x ∈ S i, JetAt r (f i) x B

namespace UniformJets

theorem mono_set {S T : ι → Set E} {f : ι → E → F} (h : UniformJets S f)
    (hT : ∀ i, T i ⊆ S i) : UniformJets T f := fun r =>
  (h r).imp fun _ hB i x hx => hB i x (hT i hx)

theorem reindex {S : ι → Set E} {f : ι → E → F} (h : UniformJets S f) (e : κ → ι) :
    UniformJets (fun k => S (e k)) (fun k => f (e k)) := fun r =>
  (h r).imp fun _ hB k x hx => hB (e k) x hx

theorem congr {S : ι → Set E} {f g : ι → E → F} (h : UniformJets S f)
    (he : ∀ i, ∀ x ∈ S i, g i =ᶠ[𝓝 x] f i) : UniformJets S g := fun r =>
  (h r).imp fun _ hB i x hx => (hB i x hx).congr (he i x hx)

theorem of_compact {S : Set E} {f : E → F} (hS : IsCompact S)
    (hf : ∀ x ∈ S, ∀ r : ℕ, ContDiffAt ℝ r f x) :
    UniformJets (fun _ : ι => S) (fun _ => f) := fun r => by
  obtain ⟨B, -, hB⟩ := JetAt.compact (r := r) hS fun x hx => hf x hx r
  exact ⟨B, fun _ => hB⟩

theorem sum_elim {S : Set E} {f : ι → E → F} {g : κ → E → F}
    (hf : UniformJets (fun _ => S) f) (hg : UniformJets (fun _ => S) g) :
    UniformJets (fun _ => S) (Sum.elim f g) := fun r => by
  obtain ⟨A, hA⟩ := hf r
  obtain ⟨B, hB⟩ := hg r
  refine ⟨max A B, fun i x hx => ?_⟩
  cases i with
  | inl i => exact (hA i x hx).mono (le_max_left _ _)
  | inr k => exact (hB k x hx).mono (le_max_right _ _)

theorem mul {S : ι → Set E} {f g : ι → E → ℝ} (hf : UniformJets S f) (hg : UniformJets S g) :
    UniformJets S (fun i x => f i x * g i x) := fun r => by
  obtain ⟨A, hA⟩ := hf r
  obtain ⟨B, hB⟩ := hg r
  exact ⟨2 ^ r * A * B, fun i x hx => (hA i x hx).mul (hB i x hx)⟩

theorem comp {S : ι → Set E} {T : ι → Set F} {f : ι → E → F} {g : ι → F → G}
    (hg : UniformJets T g) (hf : UniformJets S f) (hm : ∀ i, MapsTo (f i) (S i) (T i)) :
    UniformJets S (fun i => g i ∘ f i) := fun r => by
  obtain ⟨A, hA⟩ := hf r
  obtain ⟨B, hB⟩ := hg r
  exact ⟨r.factorial * B * (max 1 A) ^ r,
    fun i x hx => (hA i x hx).comp (hB i (f i x) (hm i hx))⟩

theorem exp {S : ι → Set E} {f : ι → E → ℝ} (hf : UniformJets S f) :
    UniformJets S (fun i x => Real.exp (f i x)) := by
  obtain ⟨M, hM⟩ := hf 0
  have hm : ∀ i, MapsTo (f i) (S i) (Icc (-M) M) := fun i x hx => by
    have h := (hM i x hx).norm_le 0 le_rfl
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact abs_le.mp h
  exact (of_compact (ι := ι) (f := Real.exp) isCompact_Icc
    (fun _ _ _ => Real.contDiff_exp.contDiffAt)).comp hf hm

/-- Products of boundedly many members of one family. -/
theorem list_prod {S : Set E} {g : κ → E → ℝ} (hg : UniformJets (fun _ => S) g)
    (L : ι → List κ) (N : ℕ) (hL : ∀ i, (L i).length ≤ N) :
    UniformJets (fun _ => S) (fun i x => ((L i).map fun k => g k x).prod) := fun r => by
  obtain ⟨A, hA⟩ := hg r
  have key : ∀ N : ℕ, ∃ B : ℝ, ∀ l : List κ, l.length ≤ N → ∀ x ∈ S,
      JetAt r (fun x => (l.map fun k => g k x).prod) x B := by
    intro N
    induction N with
    | zero =>
      refine ⟨‖(1 : ℝ)‖, fun l hl x _ => ?_⟩
      obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)
      exact JetAt.const r (1 : ℝ) x
    | succ N ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max ‖(1 : ℝ)‖ (2 ^ r * A * B), fun l hl x hx => ?_⟩
      cases l with
      | nil => exact (JetAt.const r (1 : ℝ) x).mono (le_max_left _ _)
      | cons k l =>
        simp only [List.map_cons, List.prod_cons]
        exact ((hA k x hx).mul (hB l (Nat.le_of_succ_le_succ hl) x hx)).mono (le_max_right _ _)
  obtain ⟨B, hB⟩ := key N
  exact ⟨B, fun i x hx => hB (L i) (hL i) x hx⟩

end UniformJets

/-- A common bound for finitely many components bounds the jet of the vector. -/
theorem jetAt_pi {Z : Type*} [Fintype Z] {r : ℕ} {f : Z → E → F} {x : E} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ z, JetAt r (f z) x B) : JetAt r (fun y z => f z y) x B := by
  have hs : ContDiffAt ℝ r (fun y z => f z y) x := contDiffAt_pi.2 fun z => (h z).smooth
  refine ⟨hs, fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  refine ContinuousMultilinearMap.opNorm_le_bound hB fun m => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z => ?_
  have hz := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Z => F) z).iteratedFDeriv_comp_left
    hs hj'
  have he : iteratedFDeriv ℝ j (f z) x m =
      iteratedFDeriv ℝ j (fun y z => f z y) x m z := by
    change iteratedFDeriv ℝ j
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Z => F) z ∘ fun y z => f z y) x m = _
    rw [hz]
    rfl
  rw [← he]
  exact ((iteratedFDeriv ℝ j (f z) x).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right ((h z).norm_le j hj) (by positivity))

end SigmaModel.HistoryPartitionSmooth

end

module

public import SigmaModel.Proofs.Compact.LocalCentres.CentreConstruction
public import SigmaModel.Proofs.Compact.LocalCentres.DerivativeBound

/-!
# Uniform estimates for the two centre families (P2:L1008–1016)

Both constructions are assembled from the same finite patch approximation
family. The analytic estimates can therefore be applied at every site.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.CompactLocalCentres

/-- A finite family of read maps for one fine site, together with the
uniform higher derivative bounds of the patch functions. -/
structure EvaluationWitness (g : Grid) (x : g.X) (j n : ℕ)
    (τ B η D ηloc Bnear : ℝ) (A : ℕ → ℝ) where
  J : Type
  fintype : Fintype J
  nonempty : Nonempty J
  F : J → PatchMapData j n τ B η D ηloc Bnear
  r : J → PatchRead g x j
  high : ∀ b (q : Config (Patch j) n), q ∈ patchClosedChart (4 * τ) → ∀ m : ℕ,
    ‖iteratedFDeriv ℝ m (normalizedExtension (fun q => ((F b).F q : Amb n)))
      (fun y => (q y : Amb n))‖ ≤ A m

attribute [instance] EvaluationWitness.fintype EvaluationWitness.nonempty

variable {g : Grid} {x : g.X} {j n : ℕ} {τ B η D ηloc Bnear : ℝ} {A : ℕ → ℝ}

@[expose] noncomputable def EvaluationWitness.eval
    (W : EvaluationWitness g x j n τ B η D ηloc Bnear A) (V : Config g.Y n) : Sph n :=
  evaluation W.F W.r V

theorem referenceCentre_witness (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (hF : ∀ x (q : Config (Patch j) n), q ∈ patchClosedChart (4 * τ) → ∀ m : ℕ,
      ‖iteratedFDeriv ℝ m (normalizedExtension (fun q => ((F x).F q : Amb n)))
        (fun y => (q y : Amb n))‖ ≤ A m)
    (hj : 2 * j < g.coarse) (x : g.X) :
    ∃ W : EvaluationWitness g x j n τ B η D ηloc Bnear A,
      ∀ V, referenceCentre F V x = W.eval V := by
  let W : EvaluationWitness g x j n τ B η D ηloc Bnear A :=
    ⟨Orientation, inferInstance, inferInstance,
      (fun a => F (referenceSite g (orientOffset g.L a (offsets g x)))),
      (fun a => orientReadInv hj a), fun a q hq m => hF _ q hq m⟩
  exact ⟨W, fun V => referenceAverage_eval F x V hj⟩

theorem cutCentre_witness {g' : Grid}
    (F : g.X → PatchMapData j n τ B η D ηloc Bnear)
    (F' : g'.X → PatchMapData j n τ B η D ηloc Bnear)
    (hF : ∀ x (q : Config (Patch j) n), q ∈ patchClosedChart (4 * τ) → ∀ m : ℕ,
      ‖iteratedFDeriv ℝ m (normalizedExtension (fun q => ((F x).F q : Amb n)))
        (fun y => (q y : Amb n))‖ ≤ A m)
    (hF' : ∀ x (q : Config (Patch j) n), q ∈ patchClosedChart (4 * τ) → ∀ m : ℕ,
      ‖iteratedFDeriv ℝ m (normalizedExtension (fun q => ((F' x).F q : Amb n)))
        (fun y => (q y : Amb n))‖ ≤ A m)
    (s₀ : ℕ) (hj : 2 * j < g.coarse) (x : g.X) :
    ∃ W : EvaluationWitness g x j n τ B η D ηloc Bnear A,
      ∀ V, cutCentre F F' s₀ V x = W.eval V := by
  classical
  by_cases h : ∀ i, FreeAxis g s₀ (g.index x) i
  · let W : EvaluationWitness g x j n τ B η D ηloc Bnear A :=
      ⟨Orientation, inferInstance, inferInstance,
        (fun a => F' (referenceSite g' (orientOffset g'.L a (offsets g x)))),
        (fun a => orientReadInv hj a), fun a q hq m => hF' _ q hq m⟩
    refine ⟨W, fun V => ?_⟩
    rw [cutCentre, ite_eq_left h]
    exact referenceAverage_eval F' x V hj
  · let W : EvaluationWitness g x j n τ B η D ηloc Bnear A :=
      ⟨Bool × Bool, inferInstance, inferInstance,
        (fun a => F (localRepresentative g s₀ x a)),
        (fun a => orientRead hj (effectiveOrientation g s₀ (g.index x) a)),
        fun a q hq m => hF _ q hq m⟩
    refine ⟨W, fun V => ?_⟩
    rw [cutCentre, ite_eq_right h]
    exact localAverage_eval F s₀ x V hj

/-- Low-order estimates for any family represented by the witnesses. -/
theorem witness_family_low (n : ℕ) (B η : ℝ) (hB : 0 < B) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid) (j : ℕ) (τ D ηloc Bnear : ℝ) (A : ℕ → ℝ),
      0 < τ → Bnear * τ ≤ 1 / 4 →
      ∀ (S : Config g.Y n → Config g.X n),
      (∀ x, ∃ W : EvaluationWitness g x j n τ B η D ηloc Bnear A,
        ∀ V, S V x = W.eval V) →
      g.LocalCentres τ j S ∧
      (∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun V => (S V x : Amb n)))
        (ambientChart (chart (8 * τ)))) ∧
      g.CentreJetBound (8 * τ) C (η / 6) S 3 ∧
      (∀ (e : Sph n) x, S (fun _ => e) x = e) ∧
      ∀ V ∈ chart (4 * τ), ∀ V' ∈ chart (4 * τ), ∀ x (l : ℕ),
        D ≤ (l : ℝ) → (∀ Y, siteDist (g.index x) Y ≤ l → V Y = V' Y) →
        ‖(S V x : Amb n) - S V' x‖ ≤ 2 * D * Real.exp (-ηloc * l) := by
  obtain ⟨C, hC, hjet⟩ := evaluation_low_jet_uniform n B η hB hη
  refine ⟨C, hC, ?_⟩
  intro g j τ D ηloc Bnear A hτ hn S hW
  choose W hW using hW
  have hsmooth (x : g.X) :
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun V => (S V x : Amb n)))
        (ambientChart (chart (8 * τ))) := by
    simp_rw [hW x]
    exact evaluation_smooth (W x).F (W x).r (by linarith)
  have hequiv (V : Config g.Y n) (hV : V ∈ chart (8 * τ)) (a : Amb n ≃ₗᵢ[ℝ] Amb n) :
      S (rotConfig a V) = rotConfig a (S V) := by
    funext x
    rw [hW x, show rotConfig a (S V) x = rotSpin a ((W x).eval V) by rw [← hW x]; rfl]
    exact evaluation_equivariant (W x).F (W x).r V hV a (by linarith)
  refine ⟨⟨fun V hV a => hequiv V (fun b => (hV b).trans (by linarith)) a, ?_, ?_⟩,
    hsmooth, ?_, ?_, ?_⟩
  · intro V V' x he
    rw [hW x, hW x]
    exact evaluation_local (W x).F (W x).r V V' he
  · intro x
    exact (hsmooth x).mono (fun v hv => by
      obtain ⟨hnz, hq⟩ := hv
      exact ⟨hnz, fun b => (hq b).trans (by linarith)⟩)
  · intro V hV x m hm hm' I v hv
    simp_rw [hW x]
    exact hjet g x j τ D ηloc Bnear (W x).J (W x).F (W x).r (by linarith)
      V hV m hm hm' I v hv
  · intro e x
    have hV : (fun _ : g.Y => e) ∈ chart (8 * τ) := fun b => by simpa [chord] using hτ
    apply aligned_of_equivariant (fun V => S V x) e
    · rw [hW x]
      have h := evaluation_close (W x).F (W x).r (fun _ => e) e (Bnear * τ) (by linarith)
        (fun b => evaluationTerm_near (W x).F (W x).r b _ hV)
      exact h.trans_lt (by linarith)
    · intro a
      exact congrFun (hequiv _ hV a) x
  · intro V hV V' hV' x l hl he
    rw [hW x, hW x]
    exact evaluation_locality (W x).F (W x).r (by linarith) V V' hV hV' l hl hτ he

theorem witness_family_high (n j : ℕ) (a : ℝ) (ha : 0 < a)
    (A : ℕ → ℝ) (hA : ∀ m, 0 < A m) :
    ∃ Ader : ℕ → ℝ, (∀ m, 0 < Ader m) ∧
      ∀ (g : Grid) (τ B η D ηloc Bnear : ℝ), 0 < τ → Bnear * τ ≤ 1 / 4 →
        ∀ (S : Config g.Y n → Config g.X n),
        (∀ x, ∃ W : EvaluationWitness g x j n τ B η D ηloc Bnear A,
          ∀ V, S V x = W.eval V) →
        ∀ m : ℕ, g.CentreJetBound (4 * τ) (Ader m) (a / 2) S m := by
  obtain ⟨A', hA', hjet⟩ := evaluation_high_jet_uniform n j a ha A hA
  let Ader (m : ℕ) := 1 + ∑ k ∈ Finset.range (m + 1), A' k
  refine ⟨Ader, fun m => by
    dsimp [Ader]
    exact add_pos_of_pos_of_nonneg (by norm_num)
      (Finset.sum_nonneg fun k _ => (hA' k).le), ?_⟩
  intro g τ B η D ηloc Bnear hτ hn S hW m V hV x k hk hk' I v hv
  obtain ⟨W, hW⟩ := hW x
  simp_rw [hW]
  have h := hjet g x τ B η D ηloc Bnear W.J W.F W.r hτ (by linarith)
    W.high V hV k (by omega) I v hv
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (Finset.single_le_sum (f := A') (fun k _ => (hA' k).le)
    (Finset.mem_range.mpr (by omega : k < m+1))).trans
      (le_add_of_nonneg_left (by norm_num))

end SigmaModel.CompactLocalCentres

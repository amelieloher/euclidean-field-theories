module

public import SigmaModel.Statements.Moves.Transport
public import SigmaModel.Proofs.Moves.PenaltyJets.AffineJets
public import SigmaModel.Proofs.Obs.Jets.InverseJet

/-!
# CompactLocalJetOperatorBound (P2:L1760)

A local function does not move when the spins outside its support `P` are frozen.
Hence its derivative only sees the coordinates in `P`, and expanding each direction
into single-site directions costs `|P| ^ m`.
-/

public section

open Set Filter SigmaModel.Compact
open scoped Topology

namespace SigmaModel.CompactLocalJetOperatorBound

theorem isOpen_ambientChart_univ (X : Type*) [Finite X] (n : ℕ) :
    IsOpen (ambientChart (Set.univ : Set (Config X n))) := by
  have h : ambientChart (Set.univ : Set (Config X n)) = ⋂ x : X, {v | v x ≠ 0} := by
    ext v
    rw [Set.mem_iInter]
    exact ⟨fun hv => hv.1, fun hv => ⟨hv, Set.mem_univ _⟩⟩
  rw [h]
  exact isOpen_iInter_of_finite fun x => isOpen_ne.preimage (continuous_apply x)

/-- A multilinear map that only reads the coordinates in `P` and is bounded on single-site
directions has norm at most `C * |P| ^ m`. -/
theorem norm_le_of_single {X V W : Type*} [Fintype X] [DecidableEq X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {m : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin m => X → V) W)
    (P : Finset X) (L : (X → V) →L[ℝ] (X → V))
    (hL : ∀ w, L w = ∑ y ∈ P, Pi.single y (w y))
    (hT : T = T.compContinuousLinearMap (fun _ => L)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (I : Fin m → X) (v : Fin m → V), (∀ i, ‖v i‖ ≤ 1) →
      ‖T (fun i => Pi.single (I i) (v i))‖ ≤ C) :
    ‖T‖ ≤ C * (P.card : ℝ) ^ m := by
  apply ObsJets.multilinear_norm_le (mul_nonneg hC (pow_nonneg (Nat.cast_nonneg _) _))
  intro w hw
  have he : T w = ∑ I ∈ Fintype.piFinset (fun _ : Fin m => P),
      T (fun i => Pi.single (I i) (w i (I i))) := by
    conv_lhs => rw [hT, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    simp only [hL]
    exact T.map_sum_finset (fun i y => Pi.single y (w i y)) (fun _ => P)
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ C fun I _ => h I _ fun i =>
    (norm_le_pi_norm (w i) (I i)).trans (hw i)).trans_eq ?_
  simp [mul_comm]

end SigmaModel.CompactLocalJetOperatorBound

namespace SigmaModel

open CompactLocalJetOperatorBound

theorem CompactLocalJetOperatorBound.proof : CompactLocalJetOperatorBound.Stmt := by
  intro X E _ _ _ _ n F P hF hloc q m C _ hC hjet
  let x : X → Amb n := fun y => (q y : Amb n)
  let G := normalizedExtension F
  let L : (X → Amb n) →L[ℝ] (X → Amb n) :=
    ContinuousLinearMap.pi fun y => if y ∈ P then ContinuousLinearMap.proj y else 0
  let a : X → Amb n := fun y => if y ∈ P then 0 else x y
  have happ (v : X → Amb n) (y : X) : (a + L v) y = if y ∈ P then v y else x y := by
    by_cases hy : y ∈ P <;> simp [a, L, hy]
  have hax : a + L x = x := by
    funext y
    rw [happ]
    exact ite_self _
  have hs := isOpen_ambientChart_univ X n
  have hx : x ∈ ambientChart (Set.univ : Set (Config X n)) := by
    refine ⟨fun y => ne_zero_of_mem_unit_sphere (q y), trivial⟩
  have hev : G =ᶠ[𝓝 x] fun v => G (a + L v) := by
    have hpre : IsOpen ((fun v => a + L v) ⁻¹' ambientChart (Set.univ : Set (Config X n))) :=
      hs.preimage (continuous_const.add L.continuous)
    have hxp : x ∈ (fun v => a + L v) ⁻¹' ambientChart (Set.univ : Set (Config X n)) := by
      change a + L x ∈ ambientChart (Set.univ : Set (Config X n))
      rw [hax]
      exact hx
    filter_upwards [hs.mem_nhds hx, hpre.mem_nhds hxp] with v hv hv'
    obtain ⟨hv, -⟩ := hv
    obtain ⟨hv', -⟩ := hv'
    unfold G normalizedExtension
    rw [dite_eq_left hv, dite_eq_left hv']
    apply hloc
    intro y hy
    have : (a + L v) y = v y := by rw [happ, ite_eq_left hy]
    simp only [unitSpin, this]
  have hT : iteratedFDeriv ℝ m G x =
      (iteratedFDeriv ℝ m G x).compContinuousLinearMap (fun _ => L) := by
    have h := PenaltyJets.iteratedFDeriv_comp_affine_of_isOpen hs hF L a x
      (by rw [hax]; exact hx) m
    rw [hax] at h
    exact (hev.iteratedFDeriv ℝ m).self_of_nhds.trans h
  refine norm_le_of_single _ P L (fun w => ?_) hT hC fun I v hv => hjet I v hv
  funext y
  rw [Finset.sum_apply, Finset.sum_pi_single]
  by_cases hy : y ∈ P <;> simp [L, hy]

end SigmaModel

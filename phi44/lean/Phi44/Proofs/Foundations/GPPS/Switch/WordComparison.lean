module

public import Phi44.Proofs.Foundations.GPPS.Switch.WordMass
public import Phi44.Proofs.Foundations.GPPS.Switch.CollisionRatio
import Phi44.Proofs.Foundations.GPPS.Switch.FiniteComparison

/-! # The collision estimate for the tested good lifts -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS Phi44.Proofs.GPPS.Lifts

variable {V : Type} [Encodable V] {U : Finset V} {ghost : Bool}
    {N : ℕ} {n m : Current (Option V)} {A B : Moment V}

/-- The expectation under the local complete-block laws, before passing to
their common subsequential limit. -/
@[expose] public noncomputable def blockTestMean (g lam : ℝ) (N : ℕ) (U : Finset V)
    (ghost : Bool) (n m : Current (Option V)) (A B : Moment V)
    (F : TangledGraph V (Port V) → ℝ≥0∞) : ℝ≥0∞ := by
  classical
  exact ∑ τ : LocalTanglings U n m A B,
    tanglingWeight (fun s t => blockTanglingMass g lam N s t) U n m A B τ *
      F (uncolouredGraph U ghost (labelTanglings U n m A B τ) A B)

/-- The normalized pair mass restricted to individually good lifts. -/
@[expose] public noncomputable def goodPairSum (g lam : ℝ) (N : ℕ) (U : Finset V)
    (ghost : Bool) (K K' : Edge (Option V) → ℝ≥0) (n m : Current (Option V)) (A B : Moment V)
    (F : TangledGraph V (Port V) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' (a : Current (Option (V × Fin N))) (b : Current (Option (V × Fin N))),
    selectedLiftWeight g lam U ghost K 0 A n true a *
    selectedLiftWeight g lam U ghost K' A B m true b * F (microReader U ghost (A + B) (a + b))

/-- The good tested mass differs from the block test mean times the good
pair mass only through the negligible proportion of coinciding exterior
placements. -/
public theorem goodPairSum_comparison (hn : Supported U ghost n) (hm : Supported U ghost m)
    (hN : ∀ x ∈ U, A x + B x ≤ N)
    (hG : 0 < goodPlacementCount U n A N * goodPlacementCount U m B N)
    (g lam : ℝ) (K K' : Edge (Option V) → ℝ≥0)
    (F : TangledGraph V (Port V) → ℝ≥0∞) (hf : IsGraphTest F)
    {C : ℝ≥0} (hC : ∀ G, F G ≤ C)
    (hsize : ∀ x : U, (portList U n A x).length + (portList U m B x).length ≤ N)
    (h₁ : ∀ x : U, 0 < blockMass g lam N (blockMarks N 0 (portList U n A x).length))
    (h₁' : ∀ x : U, blockMass g lam N (blockMarks N 0 (portList U n A x).length) < ⊤)
    (h₂ : ∀ x : U, 0 < blockMass g lam N (blockMarks N (portList U n A x).length (portList U m B x).length))
    (h₂' : ∀ x : U, blockMass g lam N (blockMarks N (portList U n A x).length (portList U m B x).length) < ⊤) :
    let M := liftMass g lam U ghost K A n true N * liftMass g lam U ghost K' B m true N
    let R := (safePlacementCount U n m A B N : ℝ≥0∞) /
        ((goodPlacementCount U n A N * goodPlacementCount U m B N : ℕ) : ℝ≥0∞)
    let T := blockTestMean g lam N U ghost n m A B F
    M * R * T ≤ goodPairSum g lam N U ghost K K' n m A B F ∧
      goodPairSum g lam N U ghost K K' n m A B F ≤ M * R * T + M * (1 - R) * C := by
  classical
  have hA (x : V) (hx : x ∈ U) : (0 : Moment V) x + A x ≤ N := by
    have := hN x hx
    simp
    omega
  let c := liftCoefficient g lam N U K A n * liftCoefficient g lam N U K' B m
  let D := (∏ x : U, blockMass g lam N (blockMarks N 0 (degree n (some x.val) + A x))) *
    (∏ x : U, blockMass g lam N (blockMarks N 0 (degree m (some x.val) + B x)))
  let T := blockTestMean g lam N U ghost n m A B F
  let good (p : Words N n × Words N m) := goodWord hn 0 A p.1 ∧ goodWord hm A B p.2
  let safe (p : Words N n × Words N m) := ∀ x : U,
    SafeAssignment (blockMarks N 0 (A x)) (blockMarks N (A x) (B x))
      (wordEquiv hn p.1 x) (wordEquiv hm p.2 x)
  let W (p : Words N n × Words N m) :=
    ∑' (r : U → Current (Fin N)) (s : U → Current (Fin N)),
      wordBlockWeight hn 0 A p.1 r g lam * wordBlockWeight hm A B p.2 s g lam *
        F (microReader U ghost (A + B) (packWord hn r p.1 + packWord hm s p.2))
  have : Finite (Words N n) := Finite.of_equiv _ (wordEquiv hn).symm
  have : Finite (Words N m) := Finite.of_equiv _ (wordEquiv hm).symm
  let : Fintype (Words N n × Words N m) := Fintype.ofFinite _
  let G := Finset.univ.filter good
  let S := Finset.univ.filter safe
  have hsub (p) (hp : safe p) : good p :=
    ⟨fun x => (safeAssignment_good (hp x)).1, fun x => (safeAssignment_good (hp x)).2⟩
  have hsafe (w) (hw : safe w) : W w = D * T := by
    let p : DisjointWords U ghost N n m A B :=
      ⟨hn, hm, hN, w.1, w.2, fun x => (safe_assignment_iff_placed hn hm hN w.1 w.2 x hA).mp (hw x)⟩
    have hh := p.tested_block_sum g lam F hf hsize h₁ h₁' h₂ h₂'
    simp only [tsum_fintype] at hh
    unfold W T blockTestMean wordBlockWeight
    convert hh using 1
    all_goals congr!
  have hgood (w) (hw : good w) : W w ≤ D * C := by
    have he := tested_pair_le (fun r => wordBlockWeight hn 0 A w.1 r g lam)
      (fun s => wordBlockWeight hm A B w.2 s g lam)
      (fun r s => F (microReader U ghost (A + B) (packWord hn r w.1 + packWord hm s w.2)))
      (fun _ _ => hC _)
    change W w ≤
      ((∑' r, wordBlockWeight hn 0 A w.1 r g lam) * ∑' s, wordBlockWeight hm A B w.2 s g lam) * C at he
    unfold wordBlockWeight at he
    rw [good_word_block_sum hn 0 hA w.1 hw.1 g lam, good_word_block_sum hm A hN w.2 hw.2 g lam] at he
    exact he
  have htest : goodPairSum g lam N U ghost K K' n m A B F = c * ∑ w ∈ G, W w := by
    change (∑' a : Current (Option (V × Fin N)), ∑' b : Current (Option (V × Fin N)), _) = _
    rw [tested_goodLift_pair_words hn hm hN]
    change c * (∑' w : Words N n, ∑' z : Words N m, if good (w, z) then W (w, z) else 0) = _
    rw [← ENNReal.tsum_prod' (f := fun w => if good w then W w else 0), tsum_fintype, Finset.sum_filter]
  have hS : S.card = safePlacementCount U n m A B N := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card (α := S)]
    have he : S ≃ {w : Words N n × Words N m // safe w} :=
      Equiv.subtypeEquivRight (by intro w; simp [S])
    rw [Nat.card_congr he]
    exact card_safe_words (A := A) (B := B) hn hm hN
  have hcount₁ : Nat.card {w : Words N n // goodWord hn 0 A w} = goodPlacementCount U n A N :=
    card_good_words hn 0 A hA
  have hcount₂ : Nat.card {w : Words N m // goodWord hm A B w} = goodPlacementCount U m B N :=
    card_good_words hm A B hN
  have hG' : G.card = goodPlacementCount U n A N * goodPlacementCount U m B N := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card (α := G)]
    have he : G ≃ {w : Words N n // goodWord hn 0 A w} × {z : Words N m // goodWord hm A B z} :=
      (Equiv.subtypeEquivRight (by intro w; simp [G, good])).trans Equiv.subtypeProdEquivProd
    rw [Nat.card_congr he, Nat.card_prod, hcount₁, hcount₂]
  have hmass : liftMass g lam U ghost K A n true N * liftMass g lam U ghost K' B m true N =
      c * D * (G.card : ℝ≥0∞) := by
    rw [goodLift_word_mass hn 0 A hA, goodLift_word_mass hm A B hN, hG',
      hcount₁, hcount₂]
    push_cast
    unfold c D
    ac_rfl
  have hc : c * D * (S.card : ℝ≥0∞) * T ≤ c * ∑ w ∈ G, W w ∧
      c * ∑ w ∈ G, W w ≤ c * D * (S.card : ℝ≥0∞) * T +
        c * D * ((G.card - S.card : ℕ) : ℝ≥0∞) * C := by
    convert test_sum_comparison good safe hsub W c D T C hgood hsafe using 1
    all_goals congr!
  have hGpos : 0 < G.card := by rwa [hG']
  obtain ⟨hl, hh⟩ := safe_proportion (S := S.card) hGpos (c * D)
  rw [hl, hh, ← hmass, ← htest, hG', hS] at hc
  exact hc

end Phi44.Proofs.GPPS.Switch

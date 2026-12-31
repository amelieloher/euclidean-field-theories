module

public import SigmaModel.Proofs.Count.Mirror.Observe
public import SigmaModel.Proofs.Count.Mirror.Chains
public import SigmaModel.Proofs.Count.Mirror.Readings
public import SigmaModel.Proofs.Count.IntrinsicAligned.Aligned
public import SigmaModel.Proofs.Count.IntrinsicAligned.Split
public import SigmaModel.Proofs.Count.IntrinsicKinetic.Kinetic
public import SigmaModel.Proofs.Count.IntrinsicKinetic.RootCosine
public import SigmaModel.Proofs.Count.IntrinsicPairs.CountSmallTermPair
public import SigmaModel.Proofs.Count.IntrinsicPolynomial.Proof
public import SigmaModel.Proofs.Count.IntrinsicSmooth.Smooth

/-! # The common strength and volume of the two inclined runs (L6944). -/

public section

open Filter
open scoped Topology

namespace SigmaModel
namespace CountMirror

private structure PrefixPair (n : ℕ) (φ : ℝ → ℝ) (L : ℕ) (Cl : StepClass)
    (s : StepScales n) (C β : ℝ) where
  T : CountTower
  U : CountTower
  b : ℕ → ℝ
  b' : ℕ → ℝ
  Y : ℕ → BulkPart ℝ n
  Y' : ℕ → BulkPart ℝ n
  regularT : T.IsRegular .plus φ n L Cl
  regularU : U.IsRegular .minus φ n L Cl
  prefixT : ∀ j ≤ s.N, (T.rules Cl).HasPrefix s C β b Y j
  prefixU : ∀ j ≤ s.N, (U.rules Cl).HasPrefix s C β b' Y' j
  rangeT : ∀ i ≤ s.N, s.InRange i (b i)
  rangeU : ∀ i ≤ s.N, s.InRange i (b' i)

variable {n : ℕ} {φ : ℝ → ℝ} {L : ℕ} {Cl : StepClass} {s : StepScales n} {C β : ℝ}

private theorem resize_square (P : PrefixPair n φ L Cl s C β) {i t w : ℕ}
    [NeZero t] [NeZero w] (ht : t = w)
    (f f' : Config (Site t t) n → ℝ)
    (hf : (P.T.rules Cl).DensityAt s i (P.b i) (P.Y i) (Periods.square t t) w f)
    (hf' : (P.U.rules Cl).DensityAt s i (P.b' i) (P.Y' i) (Periods.square t t) w f')
    (he : ∀ V, f' V = f (V ∘ (AddEquiv.prodComm : Site t t ≃+ Site t t))) :
    ∃ F F' : Config (Site w w) n → ℝ,
      (P.T.rules Cl).DensityAt s i (P.b i) (P.Y i) (Periods.square w w) w F ∧
      (P.U.rules Cl).DensityAt s i (P.b' i) (P.Y' i) (Periods.square w w) w F' ∧
      ∀ V, F' V = F (V ∘ (AddEquiv.prodComm : Site w w ≃+ Site w w)) := by
  subst w
  exact ⟨f, f', hf, hf', he⟩

private theorem terminal_densities (P : PrefixPair n φ L Cl s C β)
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hsL : s.L = L) (hH : 1 < s.H)
    (i : ℕ) (hi : i ≤ s.N) (hb : ∀ k < i, P.b k = P.b' k)
    (w : ℕ) [NeZero w] (hw : ∀ k ≤ i, C * s.M k ≤ (w : ℝ)) :
    ∃ f f' : Config (Site w w) n → ℝ,
      (P.T.rules Cl).DensityAt s i (P.b i) (P.Y i) (Periods.square w w) w f ∧
      (P.U.rules Cl).DensityAt s i (P.b' i) (P.Y' i) (Periods.square w w) w f' ∧
      ∀ V, f' V = f (V ∘ (AddEquiv.prodComm : Site w w ≃+ Site w w)) := by
  have hgridT : (P.T.rules Cl).grid = CountGridKind.plus.grid φ L := P.regularT.2.1
  have hgridU : (P.U.rules Cl).grid = CountGridKind.minus.grid φ L := P.regularU.2.1
  cases i with
  | zero =>
    let X := rectChain (fun _ => w) (fun _ => w)
    have hAdm (g : ℕ → StepGrid) : X.IsAdmitted g s C 0 :=
      ⟨hi, fun k hk => by omega, fun k hk => by
        have hk' : k = 0 := by omega
        subst k
        exact Periods.long_square w w _ (hw 0 le_rfl) (hw 0 le_rfl)⟩
    have hlong := Periods.long_square w w w le_rfl le_rfl
    have hT := (P.prefixT 0 hi).2 X (hAdm _) 0 le_rfl w hlong
    have hU := (P.prefixU 0 hi).2 X (hAdm _) 0 le_rfl w hlong
    refine ⟨X.gibbs β, X.gibbs β, hT, hU, fun V => ?_⟩
    exact gibbs_swap (Periods.square w w) (Periods.square w w)
      AddEquiv.prodComm (fun _ => rfl) β V
  | succ j =>
    let : NeZero L := ⟨by omega⟩
    let X := chain φ L w j false
    let X' := chain φ L w j true
    have hcomp := chain_compatible φ L w j
    have hcomp' := chain_compatible_reflected φ L w j
    have hg : (inclinedGrid φ L).IsLawful := by
      have h := (P.regularT.2.2.2.adapted 0).regular.grid.lawful
      simpa only [P.regularT.2.1, CountGridKind.grid] using h
    have hlong (k : ℕ) : (X.per k).Long w := chain_long φ hL hg k
    have hlong' (k : ℕ) : (X'.per k).Long w :=
      long_swap (chainEquiv φ L w j k) (chain_proj φ L w j k) (hlong k)
    have ha : X.IsAdmitted (P.T.rules Cl).grid s C (j + 1) := by
      rw [hgridT]
      exact ⟨hi, hcomp, fun k hk => (hlong k).mono (hw k hk)⟩
    have ha' : X'.IsAdmitted (P.U.rules Cl).grid s C (j + 1) := by
      rw [hgridU]
      exact ⟨hi, hcomp', fun k hk => (hlong' k).mono (hw k hk)⟩
    have hf := (P.prefixT (j + 1) hi).2 X ha (j + 1) le_rfl w (hlong _)
    have hf' := (P.prefixU (j + 1) hi).2 X' ha' (j + 1) le_rfl w (hlong' _)
    have hgrids : (fun k => (CountGridKind.plus.grid φ L k).swapGrid) =
        CountGridKind.minus.grid φ L := funext (grid_swap φ L)
    have heq := observed_swap CountObserveReflection.proof hn X X'
      (CountGridKind.plus.grid φ L) P.b P.b' β (j + 1) hcomp
      (hgrids.symm ▸ hcomp') (chainEquiv φ L w j) (chain_proj φ L w j)
      (fun k hk => ⟨hb k hk, lt_of_lt_of_le
        (by have hh := height_one s hn (by simpa only [hsL] using hL) hH k; linarith)
        (P.rangeT k (hk.le.trans hi)).1⟩)
    rw [hgrids, ← hgridT, ← hgridU] at heq
    have ht : towerSide L w j j = w := by simp [towerSide]
    exact resize_square P ht _ _ hf hf' heq

private theorem equal_scalars (hI : CountIntrinsic.Stmt) (P : PrefixPair n φ L Cl s C β)
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hsL : s.L = L) (hH : 1 < s.H) (hCl : Cl.IsValid)
    (σ : ℕ → ℕ → ℝ) (C₀ : ℝ)
    (hc : ∀ i, CoefBound (P.T.formal.poly i) σ C₀ ∧ CoefBound (P.U.formal.poly i) σ C₀)
    (i : ℕ) (hi : i ≤ s.N) (hb : ∀ k < i, P.b k = P.b' k) :
    P.b i = P.b' i ∧ (P.Y i).vol = (P.Y' i).vol := by
  classical
  let W : ℝ := ∑ k ∈ Finset.range (i + 1), |C * s.M k|
  have hw : ∀ᶠ w : ℕ in atTop, W ≤ (w + 3 : ℕ) := by
    filter_upwards [eventually_ge_atTop ⌈W⌉₊] with w hw
    exact (Nat.le_ceil W).trans (by exact_mod_cast (show ⌈W⌉₊ ≤ w + 3 by omega))
  have hd (w : ℕ) : ∃ f f' : Config (Site (w + 3) (w + 3)) n → ℝ,
      W ≤ (w + 3 : ℕ) →
      (P.T.rules Cl).DensityAt s i (P.b i) (P.Y i) (Periods.square (w + 3) (w + 3))
        (w + 3) f ∧
      (P.U.rules Cl).DensityAt s i (P.b' i) (P.Y' i) (Periods.square (w + 3) (w + 3))
        (w + 3) f' ∧
      ∀ V, f' V = f (V ∘ AddEquiv.prodComm) := by
    by_cases h : W ≤ (w + 3 : ℕ)
    · have hle (k : ℕ) (hk : k ≤ i) : C * s.M k ≤ (w + 3 : ℕ) :=
        (le_abs_self _).trans ((Finset.single_le_sum (fun k _ => abs_nonneg (C * s.M k))
          (Finset.mem_range.mpr (by omega : k < i + 1))).trans h)
      obtain ⟨f, f', hf, hf', he⟩ := terminal_densities P hn hL hsL hH i hi hb (w + 3) hle
      exact ⟨f, f', fun _ => ⟨by simpa only [Nat.cast_add, Nat.cast_ofNat] using hf,
        by simpa only [Nat.cast_add, Nat.cast_ofNat] using hf', he⟩⟩
    · exact ⟨0, 0, fun h' => (h h').elim⟩
  choose f f' hf using hd
  let hframe := isFrame_basis (n := n) (by omega : 2 ≤ n)
  have hT := reading_limits hI hn rfl hCl P.regularT (by simpa only [hsL] using hL) hH
    (P.rangeT i hi) ((P.prefixT i hi).1 i le_rfl) (hc i).1 f (hw.mono fun w h => (hf w h).1) hframe
  have hU := reading_limits hI hn rfl hCl P.regularU (by simpa only [hsL] using hL) hH
    (P.rangeU i hi) ((P.prefixU i hi).1 i le_rfl) (hc i).2 f'
    (hw.mono fun w h => (hf w h).2.1) hframe
  have he := hw.mono fun w h => reading_swap hframe (f w) (f' w) (hf w h).2.2
  exact ⟨tendsto_nhds_unique hT.2 (hU.2.congr' (he.mono fun _ h => h.2)),
    tendsto_nhds_unique hT.1 (hU.1.congr' (he.mono fun _ h => h.1))⟩

end CountMirror

private theorem commonMirror_of_intrinsic (hI : CountIntrinsic.Stmt) : CountCommonMirror.Stmt := by
  intro n hn φ hφ Cl hCl L hL hEven T U hT hU σ C₀ hc s C β b b' Y Y' hsL hH hb hb' hr hp
  let P : CountMirror.PrefixPair n φ L Cl s C β :=
    ⟨T, U, b, b', Y, Y', hT, hU, fun j hj => (hp j hj).1, fun j hj => (hp j hj).2,
      fun j hj => (hr j hj).1, fun j hj => (hr j hj).2⟩
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    exact CountMirror.equal_scalars hI P hn hL hsL hH hCl σ C₀ hc i hi
      (fun k hk => (ih k hk (hk.le.trans hi)).1)

theorem CountCommonMirror.proof : CountCommonMirror.Stmt :=
  commonMirror_of_intrinsic (countIntrinsic CountIntrinsicAligned.proof CountIntrinsicSplit.proof
    CountIntrinsicKinetic.proof CountIntrinsicPolynomial.proof CountIntrinsicSmooth.proof
    CountRootCosine.proof CountSmallTermPair.proof)

end SigmaModel

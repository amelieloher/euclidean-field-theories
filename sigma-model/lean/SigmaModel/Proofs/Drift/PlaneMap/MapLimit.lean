module

public import SigmaModel.Proofs.Drift.PlaneMap.ScalarFold
public import SigmaModel.Proofs.Drift.PlaneMap.ScalarLimit
public import SigmaModel.Proofs.Drift.PlaneMap.Grid
public import SigmaModel.Statements.Drift.MapRegularity
import SigmaModel.Proofs.Drift.PlaneMap.FiniteSmooth
import SigmaModel.Proofs.Drift.PlaneMap.Norms
import SigmaModel.Proofs.Drift.PlaneMap.SchurDerivative

/-! The entrywise limits of the three degrees in `DriftPlaneMap` (L2264–2271, L2302). -/

public section

open Filter
open scoped Matrix Topology

namespace SigmaModel.DriftPlaneMap

private theorem square_schur_limit {φ : ℝ → ℝ} {L : ℕ} [NeZero L]
    {A : ℕ → ℝ} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hk : Summable fun x => |κ x|)
    (hc : (ordinaryGrid φ L).IsCovariance κ C)
    (hk' : Summable fun x => |(ordinaryGrid φ L).nextForm C x|)
    (x y : Lattice) :
    Tendsto (fun s : ℕ =>
      let P := Periods.square (L * (s + 3)) (L * (s + 3))
      let P' := Periods.square (s + 3) (s + 3)
      let Q := driftAverageMatrix (ordinaryGrid φ L) P P'
      let K := Matrix.of (foldKernel P.lift P.proj (convKer κ))
      let S : Matrix (Site (s + 3) (s + 3)) (Site (s + 3) (s + 3)) ℝ :=
        1 - Q * (K + Qᵀ * Q)⁻¹ * Qᵀ
      S (P'.proj x) (P'.proj y)) atTop (𝓝 ((ordinaryGrid φ L).nextForm C (y - x))) := by
  refine (tendsto_fold_convKernel _ hk' x y).congr fun s => ?_
  let P := Periods.square (L * (s + 3)) (L * (s + 3))
  let P' := Periods.square (s + 3) (s + 3)
  let Q := driftAverageMatrix (ordinaryGrid φ L) P P'
  let K := Matrix.of (foldKernel P.lift P.proj (convKer κ))
  have hQ := average_matrix_eq_fold (ordinaryGrid φ L) hg.lawful P P'
  have hS := schur_fold φ L (s + 3) hg hk hc
  change foldKernel P'.lift P'.proj (convKer ((ordinaryGrid φ L).nextForm C))
    (P'.proj x) (P'.proj y) =
      (1 - Q * (K + Qᵀ * Q)⁻¹ * Qᵀ :
        Matrix (Site (s + 3) (s + 3)) (Site (s + 3) (s + 3)) ℝ) (P'.proj x) (P'.proj y)
  have he : Q = foldKernel P'.lift P.proj (ordinaryGrid φ L).avg := hQ
  rw [he]
  exact congrFun (congrFun hS.symm (P'.proj x)) (P'.proj y)

theorem map_limit_from_corrections {d : ℕ} {φ : ℝ → ℝ} {L : ℕ} [NeZero L]
    {A : ℕ → ℝ} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hk : Summable fun x => |κ x|)
    (hc : (ordinaryGrid φ L).IsCovariance κ C)
    (hk' : Summable fun x => |(ordinaryGrid φ L).nextForm C x|)
    (heven : ∀ x, (ordinaryGrid φ L).nextForm C (-x) = (ordinaryGrid φ L).nextForm C x)
    (T : DriftTensors d Lattice) (hK : T.K = convKer κ) (t : ℝ)
    {h : ℝ} (hh : 0 < h) (hF : IsDriftTensor h T.F) (hG : IsDriftTensor h T.G)
    (D₂ : Fin 2 → DriftTensor d Lattice 2) (D₄ : Fin 2 → DriftTensor d Lattice 4)
    (D₆ : Fin 2 → DriftTensor d Lattice 6)
    (hD₂ : IsDriftPlaneCorrections φ L T 2 D₂)
    (hD₄ : IsDriftPlaneCorrections φ L T 4 D₄)
    (hD₆ : IsDriftPlaneCorrections φ L T 6 D₆)
    (k : Fin 2 → Lattice → ℝ)
    (hk₂ : ∀ p I w, D₂ p I w = k p (I 1 - I 0) * inner ℝ (w 0) (w 1)) :
    IsDriftPlaneMap φ L T t
      ⟨convKer (fun x => (ordinaryGrid φ L).nextForm C x + t * k 0 x + t ^ 2 * k 1 x),
        (fun I w => D₄ 0 I w + t * D₄ 1 I w), D₆ 1⟩ := by
  let P (s : ℕ) := Periods.square (L * (s + 3)) (L * (s + 3))
  let P' (s : ℕ) := Periods.square (s + 3) (s + 3)
  let Q (s : ℕ) := driftAverageMatrix (ordinaryGrid φ L) (P s) (P' s)
  let S (s : ℕ) : Matrix (Site (s + 3) (s + 3)) (Site (s + 3) (s + 3)) ℝ :=
    1 - Q s * (Matrix.of (T.fold (P s)).K + (Q s)ᵀ * Q s)⁻¹ * (Q s)ᵀ
  let D (s m : ℕ) := driftFiniteCorrections (Q s) (T.fold (P s)) m
  have hs (x y : Lattice) :
      Tendsto (fun s => S s ((P' s).proj x) ((P' s).proj y)) atTop
        (𝓝 ((ordinaryGrid φ L).nextForm C (y - x))) := by
    have he (s : ℕ) : (T.fold (P s)).K = foldKernel (P s).lift (P s).proj (convKer κ) := by
      unfold DriftTensors.fold
      rw [hK]
    simpa only [S, he] using square_schur_limit hg hk hc hk' x y
  have hsplit (m : ℕ) (I : Fin m → Lattice) (w : Fin m → Amb d) (s : ℕ) :=
    finite_map_split (Q s) (T.fold (P s)) t
      (fun y => by rw [average_matrix_row_sum hg]; exact one_ne_zero)
      (fold_tensor_multilinear (P s) hh hF) (fold_tensor_multilinear (P s) hh hG)
      m (fun i => (P' s).proj (I i)) w
  have hcorr {m : ℕ} {J : Fin 2 → DriftTensor d Lattice m}
      (hJ : IsDriftPlaneCorrections φ L T m J) (I : Fin m → Lattice) (w : Fin m → Amb d) :
      Tendsto (fun s => (D s m).1 (fun i => (P' s).proj (I i)) w) atTop (𝓝 (J 0 I w)) ∧
      Tendsto (fun s => (D s m).2 (fun i => (P' s).proj (I i)) w) atTop (𝓝 (J 1 I w)) := by
    refine ⟨?_, ?_⟩
    · simpa only [eq_self, ite_true] using hJ 0 I w
    · simpa only [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using hJ 1 I w
  intro m hm I w
  rcases hm with rfl | rfl | rfl
  · obtain ⟨h₀, h₁⟩ := hcorr hD₂ I w
    have hquad := (((hs (I 0) (I 1)).add (hs (I 1) (I 0))).div_const 2).mul
      (tendsto_const_nhds (x := inner ℝ (w 0) (w 1)))
    have h' := (hquad.add ((tendsto_const_nhds (x := t)).mul h₀)).add
      ((tendsto_const_nhds (x := t ^ 2)).mul h₁)
    have hr (s : ℕ) := hsplit 2 I w s
    have hrev : (ordinaryGrid φ L).nextForm C (I 0 - I 1) =
        (ordinaryGrid φ L).nextForm C (I 1 - I 0) := by
      rw [← neg_sub, heven]
    rw [hrev, hk₂ 0, hk₂ 1] at h'
    have he (v : ℝ) : (v + v) / 2 = v := by ring
    rw [he] at h'
    convert h'.congr (fun s => ?_) using 1
    · simp only [DriftTensors.entry, convKer]
      congr 1
      ring
    · symm
      simpa [driftSquareMap, P, P', Q, S, D, quadratic_derivative] using hr s
  · obtain ⟨h₀, h₁⟩ := hcorr hD₄ I w
    have h' := h₀.add ((tendsto_const_nhds (x := t)).mul h₁)
    refine h'.congr fun s => ?_
    symm
    simpa [driftSquareMap, P, P', Q, D] using hsplit 4 I w s
  · obtain ⟨_, h₁⟩ := hcorr hD₆ I w
    refine h₁.congr fun s => ?_
    symm
    simpa [driftSquareMap, P, P', Q, D] using hsplit 6 I w s

end SigmaModel.DriftPlaneMap

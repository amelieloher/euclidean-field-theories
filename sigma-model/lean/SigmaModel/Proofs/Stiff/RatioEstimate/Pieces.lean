module

public import SigmaModel.Statements.Stiff.Reference
public import SigmaModel.Proofs.Obs.FreeStep.Symbol
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry
public import SigmaModel.Proofs.Stiff.RatioEstimate.Tensors
import SigmaModel.Proofs.Stiff.RatioEstimate.Steps
import SigmaModel.Proofs.Stiff.RatioEstimate.Lift
import SigmaModel.Proofs.Stiff.RatioEstimate.Pole
import SigmaModel.Proofs.Drift.OneStep.KernelNorm
import SigmaModel.Proofs.Drift.OneStep.TensorNorm

/-!
# The estimates of the main case of `ReferenceRatioEstimate`

P2:L2995--L3019. The period error and the regular jet error at one displacement, the bound of
the discrepancy, and the affine coefficient of the prediction.
-/

public section

open scoped ENNReal Matrix
open SigmaModel.Pred SigmaModel.Stiff SigmaModel.Compact

namespace SigmaModel.ReferenceRatioEstimate

open FreeStep DriftHighPrediction

/-- The period error of the finite map of the trajectory at one displacement. -/
theorem period_entry {d L s : ℕ} [NeZero L] [NeZero s] {φ : ℝ → ℝ} {t r c C : ℝ}
    (ht : 0 < t) (hc : 0 ≤ c) (hC : 0 ≤ C) (T T' : DriftSeries d Lattice) {κ' : Lattice → ℝ}
    (hK : (T'.eval (t / r)).K = convKer κ') (hexp : Real.exp (-c * s) ≤ t ^ 2)
    (hper : driftTensorNorm (Periods.square s s).dist c (fun I w =>
        driftSquareMap φ L s (T.eval t) t 2 I w -
          r * ((T'.eval (t / r)).fold (Periods.square s s)).entry 2 I w) ≤
      ENNReal.ofReal (C * (t ^ 3 + t * Real.exp (-c * s))))
    (V : DriftTensors d (Site (L * s) (L * s)))
    (hV : V = (T.eval t).fold (Periods.square (L * s) (L * s)))
    (e : Amb d) (he : inner ℝ e e = (1 : ℝ)) (hn : ‖e‖ ≤ 1) (z : Site s s) :
    |driftFiniteMap (driftAverageMatrix (ordinaryGrid φ L)
        (Periods.square (L * s) (L * s)) (Periods.square s s)) V t 2 ![0, z] ![e, e] -
      r * planeFold s (convKer κ') 0 z| ≤
      C * (2 * t ^ 3) * Real.exp (-(c * (Periods.square s s).dist 0 z)) := by
  have hw : ∀ j : Fin 2, ‖(![e, e] : Fin 2 → Amb d) j‖ ≤ 1 := by
    intro j
    fin_cases j <;> exact hn
  have h := entry_le_of_norm (B := C * (t ^ 3 + t * Real.exp (-c * s))) (by positivity)
    hper ![0, z] ![e, e] hw
  have hmap : driftSquareMap φ L s (T.eval t) t 2 = driftFiniteMap (driftAverageMatrix
      (ordinaryGrid φ L) (Periods.square (L * s) (L * s)) (Periods.square s s)) V t 2 := by
    rw [hV]
    rfl
  have hentry : ((T'.eval (t / r)).fold (Periods.square s s)).entry 2 ![0, z] ![e, e] =
      planeFold s (convKer κ') 0 z := by
    change foldKernel _ _ (T'.eval (t / r)).K 0 z * inner ℝ e e = _
    rw [he, mul_one, hK]
    rfl
  rw [hmap, hentry] at h
  refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC)
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
      (le_iSup_pair _ ![0, z] 0 1) hc))) (Real.exp_pos _).le (by positivity))
  nlinarith [mul_le_mul_of_nonneg_left hexp ht.le]

/-- The regular jet estimate of the Hessian at one displacement. -/
theorem regular_entry {d : ℕ} (g : Grid) (D : ConditionalData g d) {θ Creg a t : ℝ}
    (hθ : θ ≠ 0) (hCreg : 0 ≤ Creg) (ha : 0 ≤ a) (hb : 0 < D.b) (hbt : D.b⁻¹ = t)
    {K' : Matrix g.Y g.Y ℝ} (hK' : IsScalarHessian (D.output θ) K')
    (hjet : RegularJetErrors D θ Creg a K') (e : Amb d) (he : inner ℝ e e = (1 : ℝ))
    (hn : ‖e‖ ≤ 1) (y z : g.Y) :
    |θ * K' y z - driftFiniteMap (g.Q D.φ) D.tensors t 2 ![y, z] ![e, e]| ≤
      Creg * t ^ (11 / 4 : ℝ) * Real.exp (-a * siteDist y z) := by
  have ht : 0 < t := hbt ▸ inv_pos.2 hb
  have hw : ∀ j : Fin 2, ‖(![e, e] : Fin 2 → Amb d) j‖ ≤ 1 := by
    intro j
    fin_cases j <;> exact hn
  have hq := hjet.1 2 (by simp) ![y, z] ![e, e] hw
  have hee : inner ℝ ((![e, e] : Fin 2 → Amb d) 0) ((![e, e] : Fin 2 → Amb d) 1) = (1 : ℝ) :=
    he
  rw [poleJet_const_mul _ hθ, poleJet_hessian hK', hee, mul_one, hbt] at hq
  have hpow : D.b ^ (-((8 : ℝ) - ((2 : ℕ) : ℝ)) / 2 + 1 / 4) = t ^ (11 / 4 : ℝ) := by
    rw [← hbt, Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]
    norm_num
  rw [hpow] at hq
  refine hq.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (mul_nonneg hCreg (Real.rpow_pos_of_pos ht _).le))
  have hd : siteDist y z ≤ diameter (![y, z] : Fin 2 → g.Y) :=
    (le_ciSup (f := fun k => siteDist ((![y, z] : Fin 2 → g.Y) 0) (![y, z] k))
      (Set.finite_range _).bddAbove 1).trans
      (le_ciSup (f := fun j => ⨆ k, siteDist ((![y, z] : Fin 2 → g.Y) j) (![y, z] k))
        (Set.finite_range _).bddAbove 0)
  exact mul_le_mul_of_nonpos_left (Nat.cast_le.2 hd) (neg_nonpos.2 ha)

/-- The bound of the discrepancy between the lifted Hessian and the prediction. -/
theorem discrepancy_bound {d L s : ℕ} [NeZero L] [NeZero s] {φ : ℝ → ℝ} {Ag : ℕ → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular Ag) {h h₁ t r a cR cP σ Creg CR CP B₀ e₂ e₄ e₆ : ℝ}
    (hh : 0 < h) (hh₁ : 0 < h₁) (ht : 0 < t) (ht1 : t ≤ 1) (hσa : σ ≤ a) (hσR : σ ≤ cR / 2)
    (hσP : σ ≤ cP / 2) (hcR : 0 < cR) (hcP : 0 < cP) (hCreg : 0 ≤ Creg) (hCR : 0 ≤ CR)
    (hCP : 0 ≤ CP) (he₂ : 0 ≤ e₂) (he₄ : 0 ≤ e₄) (he₆ : 0 ≤ e₆) {κ κs κs' : Lattice → ℝ}
    (hwκ : Summable fun x => |κ x| * Real.exp (h * latticeSize x))
    (hwκs : Summable fun x => |κs x| * Real.exp (h * latticeSize x))
    (heκ : ∀ x, κ (-x) = κ x) (heκs : ∀ x, κs (-x) = κs x)
    (hstrip : driftStripNorm (fun y => κ y - κs y) h ≤ ENNReal.ofReal e₂)
    {C Cs : Lattice → Lattice → ℝ} (hC : (ordinaryGrid φ L).IsCovariance κ C)
    (hCs : (ordinaryGrid φ L).IsCovariance κs Cs)
    (heN : ∀ x, (ordinaryGrid φ L).nextForm C (-x) = (ordinaryGrid φ L).nextForm C x)
    (heNs : ∀ x, (ordinaryGrid φ L).nextForm Cs (-x) = (ordinaryGrid φ L).nextForm Cs x)
    (A V : DriftTensors d (Site (L * s) (L * s)))
    (hAK : A.K = planeFold (L * s) (convKer κ)) (hVK : V.K = planeFold (L * s) (convKer κs))
    (hAin : TensorInput (h₁ / 2) B₀ A) (hVin : TensorInput (h₁ / 2) B₀ V)
    (h4 : driftTensorNorm (fun x y => (siteDist x y : ℝ)) h₁ (A.entry 4 - V.entry 4) ≤
      ENNReal.ofReal e₄)
    (h6 : driftTensorNorm (fun x y => (siteDist x y : ℝ)) h₁ (A.entry 6 - V.entry 6) ≤
      ENNReal.ofReal e₆)
    (Q : Matrix (Site s s) (Site (L * s) (L * s)) ℝ)
    (hQ : Q = driftAverageMatrix (ordinaryGrid φ L) (Periods.square (L * s) (L * s))
      (Periods.square s s))
    (hline : ∀ A₁ A₂ : DriftTensors d (Site (L * s) (L * s)),
      A₁.K = planeFold (L * s) (convKer κ) → A₂.K = planeFold (L * s) (convKer κs) →
      (∀ U ∈ ({A₁, A₂} : Set (DriftTensors d (Site (L * s) (L * s)))),
        TensorInput (h₁ / 2) B₀ U) →
      DriftCorrectionLineBound (Periods.square s s).dist cR CR
        (∑ j ∈ ({2, 4, 6} : Finset ℕ), driftTensorNorm (Periods.square (L * s) (L * s)).dist
          (min (h / 2) (h₁ / 2) / 2) (A₁.entry j - A₂.entry j))
        (fun u p => if p = 0 then (driftFiniteCorrections Q (A₁.mix A₂ u) 2).1
          else (driftFiniteCorrections Q (A₁.mix A₂ u) 2).2))
    (e : Amb d) (he : inner ℝ e e = (1 : ℝ)) (hn : ‖e‖ ≤ 1) (X : Site s s → ℝ)
    (hreg : ∀ z, |X z - driftFiniteMap Q A t 2 ![0, z] ![e, e]| ≤
      Creg * t ^ (11 / 4 : ℝ) * Real.exp (-a * siteDist 0 z))
    (hper : ∀ z, |driftFiniteMap Q V t 2 ![0, z] ![e, e] - r * planeFold s (convKer κs') 0 z| ≤
      CP * (2 * t ^ 3) * Real.exp (-(cP * (Periods.square s s).dist 0 z))) (z : Site s s) :
    |X z - (r * planeFold s (convKer κs') 0 z +
        planeFold s (convKer ((ordinaryGrid φ L).nextForm C)) 0 z -
        planeFold s (convKer ((ordinaryGrid φ L).nextForm Cs)) 0 z)| ≤
      (Creg + CR * (2 * latticeExpSum (3 * h / 8) + 2) + 2 * CP) *
        (t * e₂ + t * e₄ + t ^ 2 * e₆ + t ^ (5 / 2 : ℝ)) * Real.exp (-σ * siteDist 0 z) := by
  have hS : 0 < latticeExpSum (3 * h / 8) := latticeExpSum_pos (by positivity)
  have hw : ∀ j : Fin 2, ‖(![e, e] : Fin 2 → Amb d) j‖ ≤ 1 := by
    intro j
    fin_cases j <;> exact hn
  have hee : inner ℝ ((![e, e] : Fin 2 → Amb d) 0) ((![e, e] : Fin 2 → Amb d) 1) = (1 : ℝ) :=
    he
  have hexps : Real.exp (-(cR * ⨆ a, ⨆ b, (Periods.square s s).dist
        ((![0, z] : Fin 2 → Site s s) a) (![0, z] b))) ≤
      Real.exp (-(cR * (Periods.square s s).dist 0 z)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
      (le_iSup_pair _ ![0, z] 0 1) hcR.le))
  have hA2K : (⟨V.K, V.F, A.G⟩ : DriftTensors d (Site (L * s) (L * s))).K =
      planeFold (L * s) (convKer κs) := hVK
  have hA2in : TensorInput (h₁ / 2) B₀
      (⟨V.K, V.F, A.G⟩ : DriftTensors d (Site (L * s) (L * s))) := by
    intro m hm
    rcases hm with rfl | rfl
    · exact hVin 4 (Or.inl rfl)
    · exact hAin 6 (Or.inr rfl)
  have hset (B₁ : DriftTensors d (Site (L * s) (L * s))) (hB₁ : TensorInput (h₁ / 2) B₀ B₁) :
      ∀ U ∈ ({A, B₁} : Set (DriftTensors d (Site (L * s) (L * s)))),
        TensorInput (h₁ / 2) B₀ U := by
    intro U hU
    rcases hU with h' | h'
    · rw [h']
      exact hAin
    · rw [h']
      exact hB₁
  have line1 := hline A V hAK hVK (hset V hVin)
  have line0 := hline A _ hAK hA2K (hset _ hA2in)
  have δ1 := input_distance hh hh₁ he₂ he₄ he₆ hwκ hwκs heκ heκs hstrip A V hAK hVK h4 h6
  have h6' : driftTensorNorm (fun x y => (siteDist x y : ℝ)) h₁
      (A.entry 6 - (⟨V.K, V.F, A.G⟩ : DriftTensors d (Site (L * s) (L * s))).entry 6) ≤
      ENNReal.ofReal 0 := by
    have : A.entry 6 - (⟨V.K, V.F, A.G⟩ : DriftTensors d (Site (L * s) (L * s))).entry 6 =
        0 := sub_self A.G
    rw [this, DriftMapOneStepBounds.tensorNorm_zero]
    exact zero_le
  have δ0 := input_distance hh hh₁ he₂ he₄ le_rfl hwκ hwκs heκ heκs hstrip A _ hAK hA2K h4 h6'
  rw [add_zero] at δ0
  have hc1 := line_difference hCR (δ := e₂ * latticeExpSum (3 * h / 8) + e₄) (by positivity)
    δ0 line0 0 ![0, z] ![e, e] hw
  have hc2 := line_difference hCR (δ := e₂ * latticeExpSum (3 * h / 8) + e₄ + e₆)
    (by positivity) δ1 line1 1 ![0, z] ![e, e] hw
  rw [mix_zero, mix_one] at hc1 hc2
  have eA : (driftFiniteCorrections Q (⟨V.K, V.F, A.G⟩ :
      DriftTensors d (Site (L * s) (L * s))) 2).1 = (driftFiniteCorrections Q V 2).1 := rfl
  change |(driftFiniteCorrections Q (⟨V.K, V.F, A.G⟩ :
      DriftTensors d (Site (L * s) (L * s))) 2).1 ![0, z] ![e, e] -
    (driftFiniteCorrections Q A 2).1 ![0, z] ![e, e]| ≤ _ at hc1
  rw [eA] at hc1
  have hfA := finite_map_fold hg (summable_abs_of_weighted hh.le hwκ) hC heN A hAK
    (hAin 4 (Or.inl rfl)).2.1 (hAin 6 (Or.inr rfl)).2.1 t ![0, z] ![e, e]
  have hfV := finite_map_fold hg (summable_abs_of_weighted hh.le hwκs) hCs heNs V hVK
    (hVin 4 (Or.inl rfl)).2.1 (hVin 6 (Or.inr rfl)).2.1 t ![0, z] ![e, e]
  simp only [← hQ] at hfA hfV
  rw [hee, mul_one] at hfA hfV
  exact collect_errors ht ht1 hσa hσR hσP hcR hcP (Nat.cast_nonneg _)
    (siteDist_le_two_square_dist 0 z) hCreg hCR hCP hS.le he₂ he₄ he₆ hfA hfV (hreg z)
    (hper z) (hc1.trans (mul_le_mul_of_nonneg_left hexps (by positivity)))
    (hc2.trans (mul_le_mul_of_nonneg_left hexps (by positivity)))

/-- The affine coefficient of the prediction differs from the coupling by the affine error of
the incoming kernel. -/
theorem affine_bound {h cS H t r B e₂ Ca E : ℝ} (hh : 0 < h) (hcS : 0 < cS) (hH : 0 < H)
    (hB : 0 ≤ B) (he₂ : 0 ≤ e₂) (hCa : 0 ≤ Ca) (hE : 0 ≤ E) (htE : t ^ (5 / 2 : ℝ) ≤ E)
    {κ κs κs' N Ns : Lattice → ℝ}
    (hAff : ∀ {B' : ℝ} {k : Lattice → ℝ}, 0 ≤ B' →
      Summable (fun x => |k x| * Real.exp (h * latticeSize x)) → (∀ x, k (-x) = k x) →
      driftStripNorm k h ≤ ENNReal.ofReal B' → |driftAffine k| ≤ Ca * B')
    (hwκ : Summable fun x => |κ x| * Real.exp (h * latticeSize x))
    (hwκs : Summable fun x => |κs x| * Real.exp (h * latticeSize x))
    (hwκs' : Summable fun x => |κs' x| * Real.exp (H * latticeSize x))
    (hwN : Summable fun x => |N x| * Real.exp (cS * latticeSize x))
    (hwNs : Summable fun x => |Ns x| * Real.exp (cS * latticeSize x))
    (heκ : ∀ x, κ (-x) = κ x) (heκs : ∀ x, κs (-x) = κs x)
    (haffN : driftAffine N = driftAffine κ) (haffNs : driftAffine Ns = driftAffine κs)
    (haffκs : driftAffine κs = 1) (haffκs' : driftAffine κs' = 1)
    (hstrip : driftStripNorm (fun y => κ y - κs y) h ≤ ENNReal.ofReal e₂)
    (haffine : driftAffine κ = 1 ∨ e₂ ≤ B * t ^ (5 / 2 : ℝ))
    (W : Lattice → ℝ) (hW : W = fun y => r * κs' y + N y - Ns y) :
    (Summable fun y : Lattice => (y 0 : ℝ) ^ 2 * W y) ∧
      |driftAffine W - r| ≤ Ca * B * E := by
  have hmom (f : Lattice → ℝ) (hf : Summable fun x : Lattice => (x 0 : ℝ) ^ 2 * f x)
      (c : ℝ) : Summable fun x : Lattice => (x 0 : ℝ) ^ 2 * (c * f x) :=
    (hf.mul_left c).congr fun x => by ring
  have hmκ' := hmom _ (summable_moment_of_weighted hH hwκs') r
  have hmN := summable_moment_of_weighted hcS hwN
  have hmNs := hmom _ (summable_moment_of_weighted hcS hwNs) (-1)
  have hm2 : Summable fun x : Lattice => (x 0 : ℝ) ^ 2 * (r * κs' x + N x) :=
    (hmκ'.add hmN).congr fun x => by ring
  have hW' : W = fun y => (r * κs' y + N y) + (-1) * Ns y := by
    rw [hW]
    funext y
    ring
  have hmW : Summable fun y : Lattice => (y 0 : ℝ) ^ 2 * W y := by
    rw [hW']
    exact (hm2.add hmNs).congr fun x => by ring
  have haffW : driftAffine W - r = driftAffine κ - 1 := by
    rw [hW', driftAffine_add hm2 hmNs, driftAffine_add hmκ' hmN, driftAffine_const_mul,
      driftAffine_const_mul, haffκs', haffN, haffNs, haffκs]
    ring
  refine ⟨hmW, ?_⟩
  rw [haffW]
  rcases haffine with h' | h'
  · rw [h', sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hCa hB) hE
  have hdiff : Summable fun x => |κ x - κs x| * Real.exp (h * latticeSize x) := by
    refine (hwκ.add hwκs).of_nonneg_of_le (fun _ => by positivity) fun x => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_pos _).le
  have h1 := hAff (k := fun x => κ x - κs x) he₂ hdiff (fun x => by rw [heκ, heκs]) hstrip
  have h2 : driftAffine (fun x => κ x - κs x) = driftAffine κ - 1 := by
    have m1 := summable_moment_of_weighted hh hwκ
    have m2 := hmom _ (summable_moment_of_weighted hh hwκs) (-1)
    have e1 : (fun x => κ x - κs x) = fun x => κ x + (-1) * κs x := by
      funext x
      ring
    rw [e1, driftAffine_add m1 m2, driftAffine_const_mul, haffκs]
    ring
  rw [h2] at h1
  refine h1.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h'.trans (mul_le_mul_of_nonneg_left htE hB)) hCa

end SigmaModel.ReferenceRatioEstimate

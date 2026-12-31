module

public import SigmaModel.Proofs.Drift.TorusMatch.ActionCoefficients
import all SigmaModel.Proofs.Drift.TorusMatch.ActionCoefficients
public import SigmaModel.Proofs.Drift.TorusMatch.KineticJets
public import SigmaModel.Proofs.Drift.TorusMatch.CouplingJets
import all SigmaModel.Proofs.Drift.TorusMatch.MatchedJets
import all SigmaModel.Proofs.Drift.FiniteJoint.EnergyJets
import SigmaModel.Proofs.Drift.FiniteJoint.Fold

/-!
# The output action coefficients with the changed inverse coupling,
L2243 and L2308
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical DriftFiniteJoint DriftTorus
open scoped Topology

variable {d L s : ℕ} [NeZero L] [NeZero s]

noncomputable def foldedDiagonal (T : DriftSeries d Lattice) (m : ℕ)
    (v : Site s s → Amb d) (t : ℝ) : ℝ :=
  (((T.eval t).fold (Periods.square s s)).entry m).diag v / m.factorial

noncomputable def coupledDiagonal (T : DriftSeries d Lattice) (α ζ : ℝ) (m j : ℕ)
    (v : Site s s → Amb d) : ℝ :=
  driftFiniteCoeff j (fun t => driftCoupling α ζ t *
    foldedDiagonal T m v (t/driftCoupling α ζ t))

noncomputable def coupledActionCoeff (T : DriftSeries d Lattice) (α ζ : ℝ)
    (k : Fin 3) (v : Site s s → Amb d) : ℝ :=
  if k = 0 then coupledDiagonal T α ζ 2 0 v
  else if k = 1 then coupledDiagonal T α ζ 2 1 v+coupledDiagonal T α ζ 4 0 v
  else coupledDiagonal T α ζ 2 2 v+coupledDiagonal T α ζ 4 1 v+
    coupledDiagonal T α ζ 6 0 v

private theorem foldedDiagonal_smooth {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) (m : ℕ)
    (hm : m = 2 ∨ m = 4 ∨ m = 6) (v : Site s s → Amb d) :
    ContDiffAt ℝ 2 (foldedDiagonal T m v) 0 := by
  unfold foldedDiagonal DriftTensor.diag
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro I _
  rcases hm with rfl | rfl | rfl
  · simp only [DriftTensors.entry]
    exact (scalar_fold_smooth hh hT _ _ _).mul contDiffAt_const
  · exact quartic_fold_smooth hh hT _ _ _
  · exact sextic_fold_smooth T _ _ _

private theorem coupled_coeff_zero (T : DriftSeries d Lattice) (α ζ : ℝ)
    (m : ℕ) (v : Site s s → Amb d) :
    coupledDiagonal T α ζ m 0 v = driftFiniteCoeff 0 (foldedDiagonal T m v) := by
  unfold coupledDiagonal driftFiniteCoeff
  rw [coupling_jet_zero]

private theorem coupled_coeff_one {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) (α ζ : ℝ) (m : ℕ)
    (hm : m = 2 ∨ m = 4 ∨ m = 6) (v : Site s s → Amb d) :
    coupledDiagonal T α ζ m 1 v = α*driftFiniteCoeff 0 (foldedDiagonal T m v) +
      driftFiniteCoeff 1 (foldedDiagonal T m v) := by
  unfold coupledDiagonal driftFiniteCoeff
  rw [coupling_jet_one α ζ (foldedDiagonal_smooth hh hT m hm v)]
  norm_num [iteratedDeriv_zero]

private theorem coupled_coeff_two {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) (α ζ : ℝ) (m : ℕ)
    (hm : m = 2 ∨ m = 4 ∨ m = 6) (v : Site s s → Amb d) :
    coupledDiagonal T α ζ m 2 v = ζ*driftFiniteCoeff 0 (foldedDiagonal T m v) +
      driftFiniteCoeff 2 (foldedDiagonal T m v) := by
  unfold coupledDiagonal driftFiniteCoeff
  rw [coupling_jet_two α ζ (foldedDiagonal_smooth hh hT m hm v)]
  norm_num [iteratedDeriv_zero,Nat.factorial_two]
  ring

private theorem radial_slice_read {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (hs : 3 ≤ s) {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    {h : ℝ} {T : DriftSeries d Lattice} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (hj : IsDriftEnergyJet Finset.univ κ a T) (v : Site s s → Amb d)
    (k j : Fin 3) (hkj : k.val+j.val ≤ 2) :
    driftFiniteCoeff j.val (foldedDiagonal T (2*k.val+2) v) =
      driftFiniteCoeff k.val (radialSlice (Periods.square s s) κ a v j) := by
  rw [radialSlice_jet hκ hs ha hh hT hj v k j hkj]
  unfold foldedDiagonal driftFiniteCoeff
  rw [iteratedDeriv_div_const]
  ring

private theorem radial_slice_expand (κ : Lattice → ℝ) (a : PolyCoef)
    (v : Site s s → Amb d) (t : ℝ) :
    let f (t : ℝ) := kineticGram (foldKernel (Periods.square s s).lift
      (Periods.square s s).proj (convKer κ)) (scaledGram v t)
    let A (j h : ℕ) (t : ℝ) := ∑ y, matchedPolyPath a (j,h) v y t
    radialSlice (Periods.square s s) κ a v 0 t = f t+t*A 1 2 t+t^2*A 2 3 t ∧
      radialSlice (Periods.square s s) κ a v 1 t = A 1 1 t+t*A 2 2 t ∧
      radialSlice (Periods.square s s) κ a v 2 t = A 2 1 t := by
  simp [radialSlice,matchedPolyPath,polyOrders,Finset.filter_insert,Finset.filter_singleton,
    add_assoc]

private theorem radial_slice_coeffs (κ : Lattice → ℝ) (a : PolyCoef)
    (v : Site s s → Amb d) :
    let P := Periods.square s s
    let f (t : ℝ) := kineticGram (foldKernel P.lift P.proj (convKer κ)) (scaledGram v t)
    let A (j h : ℕ) (t : ℝ) := ∑ y, matchedPolyPath a (j,h) v y t
    let c (k j : Fin 3) := driftFiniteCoeff k.val (radialSlice P κ a v j)
    c 0 0 = f 0 ∧ c 1 0 = driftFiniteCoeff 1 f+A 1 2 0 ∧
      c 2 0 = driftFiniteCoeff 2 f+deriv (A 1 2) 0+A 2 3 0 ∧
      c 0 1 = A 1 1 0 ∧ c 1 1 = deriv (A 1 1) 0+A 2 2 0 ∧ c 0 2 = A 2 1 0 := by
  intro P f A c
  have hA (j h : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (A j h) :=
    ContDiff.sum fun y _ => matchedPolyPath_smooth a (j,h) v y
  have hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f := by
    have hg (x y : Site s s) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t => scaledGram v t x y) :=
      DriftFinite.scaledChord_smooth.comp (show ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun t : ℝ => ((v x,v y),t)) by fun_prop)
    exact (kineticGram_smooth _).comp (contDiff_pi.mpr fun x => contDiff_pi.mpr fun y => hg x y)
  let f₀ : Fin 3 → ℝ → ℝ := ![f,A 1 2,A 2 3]
  let f₁ : Fin 3 → ℝ → ℝ := ![A 1 1,A 2 2,fun _ => 0]
  have hf₀ (i : Fin 3) : ContDiff ℝ (↑(⊤ : ℕ∞)) (f₀ i) := by
    fin_cases i
    · exact hf
    · exact hA 1 2
    · exact hA 2 3
  have hf₁ (i : Fin 3) : ContDiff ℝ (↑(⊤ : ℕ∞)) (f₁ i) := by
    fin_cases i
    · exact hA 1 1
    · exact hA 2 2
    · exact contDiff_const
  have h₀ : radialSlice P κ a v 0 = fun t => ∑ j : Fin 3, t^j.val*f₀ j t := by
    funext t
    rw [(radial_slice_expand κ a v t).1]
    simp [f₀,Fin.sum_univ_three,f,A,P]
  have h₁ : radialSlice P κ a v 1 = fun t => ∑ j : Fin 3, t^j.val*f₁ j t := by
    funext t
    rw [(radial_slice_expand κ a v t).2.1]
    simp [f₁,Fin.sum_univ_three,A]
  have h₂ : radialSlice P κ a v 2 = A 2 1 := by
    funext t
    exact (radial_slice_expand κ a v t).2.2
  have h₀' (k : Fin 3) := weighted_time_coeff f₀ hf₀ k
  have h₁' (k : Fin 3) := weighted_time_coeff f₁ hf₁ k
  dsimp only [c]
  rw [h₀,h₁,h₂]
  rw [h₀' 0,h₀' 1,h₀' 2,h₁' 0,h₁' 1]
  norm_num [Fin.sum_univ_three,f₀,f₁,driftFiniteCoeff,iteratedDeriv_zero,iteratedDeriv_one]

theorem matched_action_coeff_eq_coupled {𝒞 : StepClass} {𝒯 : FormalTower}
    {κ : ℕ → Lattice → ℝ} {C : ℕ → Lattice → Lattice → ℝ} {ε : ℕ → EdgeCoef}
    (hreg : 𝒯.IsRegular 𝒞 κ C ε) (hs : 3 ≤ s) (i : ℕ)
    {σ : ℕ → ℕ → ℝ} {K h : ℝ} (hh : 0 < h)
    (ha : CoefBound (𝒯.poly (i+1)) σ K)
    {T : DriftSeries d Lattice} (hT : IsDriftJetLocal h T)
    (hj : IsDriftEnergyJet Finset.univ (κ (i+1)) (𝒯.poly (i+1)) T)
    (v : Site s s → Amb d) (k : Fin 3) :
    let I := 𝒯.input i (𝒯.poly i) (Periods.square (L*s) (L*s)) (Periods.square s s)
    matchedActionCoeff I (𝒯.poly (i+1)) (𝒯.α i) (𝒯.ζ i) k v =
      coupledActionCoeff T (𝒯.α i) (𝒯.ζ i) k v := by
  intro I
  let P := Periods.square s s
  let a := 𝒯.poly (i+1)
  let α := 𝒯.α i
  let ζ := 𝒯.ζ i
  let E (j : ℕ) := ∑ y, driftEvalFormalOuter (PowerSeries.coeff j (I.energyAt y)) v
  let A (j h : ℕ) (t : ℝ) := ∑ y, matchedPolyPath a (j,h) v y t
  let f (t : ℝ) := kineticGram (foldKernel P.lift P.proj (convKer (κ (i+1)))) (scaledGram v t)
  have hκ : IsForm 𝒞.F (κ (i+1)) :=
    hreg.tower.next i ▸ (hreg.adapted i).regular.form'
  have hc (k j : Fin 3) (hkj : k.val+j.val ≤ 2) :=
    radial_slice_read hκ hs ha hh hT hj v k j hkj
  have he (k : Fin 3) : E (2*k.val+2) = driftFiniteCoeff k.val f :=
    kinetic_coeff_match hreg i v k
  obtain ⟨h00,h10,h20,h01,h11,h02⟩ := radial_slice_coeffs (κ (i+1)) a v
  have hD (j h : ℕ) : deriv (A j h) 0 = ∑ y, deriv (matchedPolyPath a (j,h) v y) 0 := by
    apply deriv_fun_sum
    intro y _
    exact (matchedPolyPath_smooth a (j,h) v y (k := 1)).differentiable (by norm_num) 0
  have h0 := coupled_coeff_zero T (s := s) α ζ
  have h1 := coupled_coeff_one hh hT (s := s) α ζ
  have h2 := coupled_coeff_two hh hT (s := s) α ζ
  have he0 : E 2 = f 0 := by simpa [driftFiniteCoeff,iteratedDeriv_zero] using he 0
  have he1 : E 4 = driftFiniteCoeff 1 f := he 1
  have he2 : E 6 = driftFiniteCoeff 2 f := he 2
  have hc00 : driftFiniteCoeff 0 (foldedDiagonal T 2 v) = f 0 :=
    (hc 0 0 (by decide)).trans h00
  have hc01 : driftFiniteCoeff 1 (foldedDiagonal T 2 v) = A 1 1 0 :=
    (hc 0 1 (by decide)).trans h01
  have hc02 : driftFiniteCoeff 2 (foldedDiagonal T 2 v) = A 2 1 0 :=
    (hc 0 2 (by decide)).trans h02
  have hc10 : driftFiniteCoeff 0 (foldedDiagonal T 4 v) =
      driftFiniteCoeff 1 f+A 1 2 0 := (hc 1 0 (by decide)).trans h10
  have hc11 : driftFiniteCoeff 1 (foldedDiagonal T 4 v) =
      deriv (A 1 1) 0+A 2 2 0 := (hc 1 1 (by decide)).trans h11
  have hc20 : driftFiniteCoeff 0 (foldedDiagonal T 6 v) =
      driftFiniteCoeff 2 f+deriv (A 1 2) 0+A 2 3 0 := (hc 2 0 (by decide)).trans h20
  change matchedActionCoeff I a α ζ k v = coupledActionCoeff T α ζ k v
  fin_cases k
  · simp only [coupledActionCoeff,Fin.zero_eta,ite_true,h0]
    unfold matchedActionCoeff
    norm_num
    change E 2 = driftFiniteCoeff 0 (foldedDiagonal T 2 v)
    rw [hc00,he0]
  · norm_num [coupledActionCoeff]
    rw [h1 2 (by decide) v,h0, hc00,hc01,hc10]
    unfold matchedActionCoeff
    norm_num [Finset.sum_add_distrib,← Finset.mul_sum]
    change E 4+(α*E 2+A 1 1 0+A 1 2 0) = _
    rw [he0,he1]
    ring
  · norm_num [coupledActionCoeff]
    rw [h2 2 (by decide) v,h1 4 (by decide) v,h0,
      hc00,hc02,hc10,hc11,hc20]
    unfold matchedActionCoeff
    norm_num [Finset.sum_add_distrib,← Finset.mul_sum]
    change E 6+(ζ*E 2+α*E 4+_+_+A 2 1 0+A 2 2 0+α*A 1 2 0+A 2 3 0) = _
    rw [he0,he1,he2,hD 1 1,hD 1 2]
    ring

end SigmaModel.DriftTorusMatch


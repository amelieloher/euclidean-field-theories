module

public import SigmaModel.Proofs.Step.ChangeBounds.UniformInputs
public import SigmaModel.Proofs.Step.ChangeBounds.Scalars
public import SigmaModel.Proofs.Step.ChangeBounds.Pointwise
public import SigmaModel.Proofs.Step.ChangeBounds.RootBudget
public import SigmaModel.Proofs.Step.BulkTests.Proof

/-! At a regular step, choose the coefficient budgets for both change components,
using the affine strength estimate before the restored polynomial bound (L2079–L2135). -/

public section

namespace SigmaModel.ChangeBudget

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

@[expose] noncomputable def shiftBound (Cs C₁ K : ℝ) : ℝ := K + 4*C₁*(Cs+K)

@[expose] noncomputable def kineticConstant (Cl : StepClass) (t U : ℝ) : ℝ :=
  Real.exp (2*t) * (4*(Cl.c₀+2*Cl.d)) +
    Real.exp (2/Cl.R+t*U) * (4*Cl.B^2)

@[expose] noncomputable def siteCost : ℝ :=
  49 * ∑' h : ℕ, (1 + (h : ℝ))^2 * Real.exp (-(h : ℝ))

theorem siteCost_nonneg : 0 ≤ siteCost :=
  mul_nonneg (by norm_num) (tsum_nonneg fun h => by positivity)

theorem class_radius {Cl : StepClass} (h : Cl.IsValid) : 0 < Cl.R ∧ 2/Cl.R < Cl.c := by
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs := Real.sqrt_nonneg 2
  have hs' : 1 < Real.sqrt 2 := by nlinarith
  have hR : 0 < Cl.R := by
    by_contra! hR
    have hn := mul_nonpos_of_nonneg_of_nonpos h.c_pos.le hR
    linarith [h.radius]
  exact ⟨hR, (div_lt_iff₀ hR).mpr (by nlinarith [h.radius])⟩

theorem strength_control {Cl : StepClass} {Cs C₁ Ce s K Knew Q δ κ w : ℝ} {m r : ℕ}
    (X₀ : StepData) (D : BulkPart 𝕜 n) (X : StepOn 𝕜 n G G')
    (hO : X.IsOver X₀ D r Knew δ κ w true) (hL : X₀.IsLarge (m+1) Q)
    (hP : Inputs Cl Cs C₁ Ce s m K r δ X₀ D (X₀.onPlane D))
    (hCs : 0 < Cs) (hC₁ : 1 ≤ C₁) (hK : 1 ≤ K) (hs : 0 ≤ s)
    (hQ : 32*C₁*(Cs+K) ≤ Q) (hQ' : 8*K ≤ Q)
    (e v : Amb n) (hf : IsFrame e v) :
    let R := X₀.restoration D hf
    ‖R.shift‖ ≤ shiftBound Cs C₁ K * X₀.big^m ∧
      ‖R.strength - (X₀.b : 𝕜)‖ ≤ X₀.b/4 := by
  let R := X₀.restoration D hf
  let E := Cs / (X₀.g.side : ℝ)^2 * δ + K * X₀.eps^6 * X₀.big^m
  have hBulk := hO.2
  have hδ : 0 ≤ δ ∧ δ ≤ (X₀.b^2)⁻¹ := ⟨hO.regular.small.1, hBulk.small⟩
  obtain ⟨h0,h1,hsmall,hEb⟩ := error_scales hL hCs.le hC₁ hK hδ hQ
  have herr := hP.error e v hf
  change ((R.raw - Periods.plane.foldTerms (R.nominal (X₀.drop n)
    (X₀.increment n))).gather Periods.plane X₀.M').NormLe
      Periods.plane r X₀.M' X₀.u' s E at herr
  rw [Periods.foldTerms_plane] at herr
  have hshift := hP.shift.2 e v hf E h0 h1 herr
  have hinc : ‖(X₀.increment n : 𝕜)‖ ≤ K := by simpa using hP.shift.1
  have hraw : R.raw.IsRegular Periods.plane r X₀.M' X₀.u' s
      (X₀.eps ^ (1/4 : ℝ)) := hP.raw.1
  have hr : 2 ≤ r := by rcases hBulk.order with h | h <;> omega
  have hu : 0 < X₀.u' := hL.ratioU.1.trans_le hL.ratioU.2.1
  refine ⟨shift_growth hL R hC₁ hCs.le hK hEb hinc hshift, ?_⟩
  exact (bulkExtraction RawBulkTests.proof R hr hu hs hraw
    (zero_le_one.trans hL.normal.strength) (hL.le_strength (by positivity) hQ')
    hL.strength_mul_threshold_sq hsmall hinc hshift).2

theorem component_at_guard {Cl : StepClass} {Ce s K Knew Q δ κ w U : ℝ} {m r : ℕ}
    (X₀ : StepData) (D : BulkPart 𝕜 n) (X : StepOn 𝕜 n G G')
    (hO : X.IsOver X₀ D r Knew δ κ w true) (hL : X₀.IsLarge (m+1) Q)
    (hRawT : RawInput (s+1) r X) (hRawP : RawInput (s+1) r (X₀.onPlane D))
    (hEn : EnergyInput Ce (s+1) X₀ D) (hPoly : PolyInput (s+1) m K X₀ D)
    (hgeom : KineticInput Cl X₀)
    (hCl : Cl.IsValid) (hs : 0 ≤ s) (hQ4 : 4 ≤ Q)
    (hgap : (s+1)*U / (Cl.c - 2/Cl.R) ≤ Q)
    (hload : ∀ (e v : Amb n) (hf : IsFrame e v) Y l,
      coarseEndWeight Periods.plane l.1 Y ≠ 0 →
        (Periods.plane.load X₀.M' (energyKey (X₀.restoration D hf) Y l) : ℝ) ≤
        U * (1 + (euclNorm (l.1.1-l.2.1.1) + euclNorm (l.1.1-l.2.2.1)) / X₀.M'))
    (e v : Amb n) (hf : IsFrame e v)
    (hguard : ‖(X₀.restoration D hf).strength - (X₀.b : 𝕜)‖ ≤ X₀.b / 4) :
    let R := X₀.restoration D hf
    let q := X₀.eps ^ (1/4 : ℝ)
    let B := Ce * X₀.u'^2
    let C := K * X₀.eps^2 * X₀.big^m
    let z := ‖R.shift‖
    let J := siteCost * (X₀.M' : ℝ)^2
    let U₀ := (kineticConstant Cl (s+1) U)*X₀.u'
    let kinetic := fun (P : Finset G') V => R.shift * ∑ Y ∈ P,
      X.T'.foldChanges R.energyChange Y P V
    (∃ d : Finset G' → ℝ, (∀ P V, ‖kinetic P V‖ ≤ d P) ∧
        SiteLe X.T' X₀.M' s id d (J*z*U₀)) ∧
    (∃ d : Finset G' → ℝ, (∀ P V, ‖R.changeOn X.T' X.smoothOut P V - kinetic P V‖ ≤ d P) ∧
        SiteLe X.T' X₀.M' s id d
          (J*(Real.exp (2*(s+1))*(4*q+3*z*B+C)+(3*q+2*z*B)))) := by
  let R := X₀.restoration D hf
  let q := X₀.eps ^ (1/4 : ℝ)
  let B := Ce * X₀.u'^2
  let C := K * X₀.eps^2 * X₀.big^m
  let t := s+1
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hM : 1 ≤ X₀.M' := by
    exact_mod_cast (show (1 : ℝ) ≤ X₀.M' from (by linarith : 1 ≤ Q).trans hL.range.2)
  have hu : 0 < X₀.u' := hL.ratioU.1.trans_le hL.ratioU.2.1
  have hen := hEn e v hf
  have hp := hPoly e v hf R.strength hguard
  have hBulk := hO.2
  have hr : 2 ≤ r := by rcases hBulk.order with h | h <;> omega
  have hIn : CounterInput R r t q B C :=
    ⟨hr, hu, hRawP.1, (TermFamily.isRegular_iff _).mpr ⟨hM, hen⟩, hp, hRawP.2⟩
  obtain ⟨⟨hCounter⟩, ⟨hAffine⟩⟩ := counter_budgets R ht hIn
  have hRaw := hRawT.1
  rw [show X.M' = X₀.M' from congrArg StepData.M' hO.data,
    show X.u' = X₀.u' from congrArg StepData.u' hO.data,
    show X.eps = X₀.eps from congrArg StepData.eps hO.data] at hRaw
  have hV := Values.ofNorm (fun _ => tilt hf 0)
    (fun _ => by simp [Periods.diff]) hu hRaw.bound
  have hR := class_radius hCl
  have hC0 : 0 ≤ Cl.c₀ := by linarith [hCl.d_pos, hCl.d_lt]
  have hM' : (0 : ℝ) < X₀.M' := by exact_mod_cast hM
  have hgap' : 2/Cl.R + t*U/X₀.M' ≤ Cl.c := by
    have h := hgap.trans hL.range.2
    have h' := (div_le_iff₀ (sub_pos.mpr hR.2)).mp h
    have h'' := (div_le_iff₀ hM').mpr (by linarith : (s+1)*U ≤
      (Cl.c-2/Cl.R)*(X₀.M' : ℝ))
    linarith
  have hRad : R.geom.rStar = Cl.R := hgeom.radius
  have hC₀ : R.geom.c₀ = Cl.c₀ := hgeom.c₀
  have hd : R.geom.dStar = Cl.d := hgeom.d
  have hrow : ∀ e (S : Finset (EdgeOf Lattice)),
      ∑ f ∈ S, Real.exp (Cl.c * euclNorm (e.1-f.1)) * edgeAbs R e f ≤ Cl.B := by
    simpa only [edgeAbs, R, StepData.restoration] using hgeom.rows
  let hE := kineticChanges R ht (by rw [hRad]; exact hR.1) hu.le (u'_le_one hL hQ4)
    (by rw [hRad]; exact hgap') hCl.B_pos.le
    (by rw [hC₀]; exact hC0) (by rw [hd]; exact hCl.d_pos.le)
    (hload e v hf) hrow
  have hE' : Changes R.energyChange Periods.plane R.M t
      (kineticConstant Cl t U*X₀.u') := by
    convert hE using 1
    rw [hRad, hC₀, hd]
    dsimp [kineticConstant, R, StepData.restoration]
    ring
  obtain ⟨⟨d₁,h₁,hb₁⟩, ⟨d₂,h₂,hb₂⟩⟩ := component_bounds R hs hM X.smoothOut
    hV hCounter hAffine hE'
  let L := ∑' h : ℕ, (1 + (h : ℝ))^2 * Real.exp (-(h : ℝ))
  refine ⟨⟨d₁,h₁,?_⟩,⟨d₂,h₂,?_⟩⟩
  · convert hb₁ using 1
    · rfl
    change (49*L)* (R.M : ℝ)^2 * ‖R.shift‖ * (kineticConstant Cl t U * R.u) =
      (49*(R.M : ℝ)^2*L)*(‖R.shift‖*(kineticConstant Cl t U * R.u))
    ring
  · convert hb₂ using 1
    · rfl
    change (49*L)*(R.M : ℝ)^2*
        (Real.exp (2*t)*(4*q+3*‖R.shift‖*B+C)+(3*q+2*‖R.shift‖*B)) =
      (49*(R.M : ℝ)^2*L)*
        (Real.exp (2*t)*(q+(3*q+3*‖R.shift‖*B+C))+(3*q+2*‖R.shift‖*B))
    ring

theorem component_at {Cl : StepClass} {Cs C₁ Ce s K Knew Q δ κ w U : ℝ} {m r : ℕ}
    (X₀ : StepData) (D : BulkPart 𝕜 n) (X : StepOn 𝕜 n G G')
    (hO : X.IsOver X₀ D r Knew δ κ w true) (hL : X₀.IsLarge (m+1) Q)
    (hX : Inputs Cl Cs C₁ Ce (s+1) m K r δ X₀ D X)
    (hP : Inputs Cl Cs C₁ Ce (s+1) m K r δ X₀ D (X₀.onPlane D))
    (hCl : Cl.IsValid) (hs : 0 ≤ s) (hCs : 0 < Cs) (hC₁ : 1 ≤ C₁)
    (hK : 1 ≤ K)
    (hQ : 32*C₁*(Cs+K) ≤ Q) (hQ' : 8*K ≤ Q) (hQ4 : 4 ≤ Q)
    (hgap : (s+1)*U / (Cl.c - 2/Cl.R) ≤ Q)
    (hload : ∀ (e v : Amb n) (hf : IsFrame e v) Y l,
      coarseEndWeight Periods.plane l.1 Y ≠ 0 →
        (Periods.plane.load X₀.M' (energyKey (X₀.restoration D hf) Y l) : ℝ) ≤
        U * (1 + (euclNorm (l.1.1-l.2.1.1) + euclNorm (l.1.1-l.2.2.1)) / X₀.M'))
    (e v : Amb n) (hf : IsFrame e v) :
    let R := X₀.restoration D hf
    let q := X₀.eps ^ (1/4 : ℝ)
    let B := Ce * X₀.u'^2
    let C := K * X₀.eps^2 * X₀.big^m
    let z := ‖R.shift‖
    let J := siteCost * (X₀.M' : ℝ)^2
    let U₀ := (kineticConstant Cl (s+1) U)*X₀.u'
    let kinetic := fun (P : Finset G') V => R.shift * ∑ Y ∈ P,
      X.T'.foldChanges R.energyChange Y P V
    (∃ d : Finset G' → ℝ, (∀ P V, ‖kinetic P V‖ ≤ d P) ∧
        SiteLe X.T' X₀.M' s id d (J*z*U₀)) ∧
    (∃ d : Finset G' → ℝ, (∀ P V, ‖R.changeOn X.T' X.smoothOut P V - kinetic P V‖ ≤ d P) ∧
        SiteLe X.T' X₀.M' s id d
          (J*(Real.exp (2*(s+1))*(4*q+3*z*B+C)+(3*q+2*z*B)))) := by
  obtain ⟨-, hguard⟩ := strength_control X₀ D X hO hL hP hCs hC₁ hK
    (by linarith : 0 ≤ s+1) hQ hQ' e v hf
  exact component_at_guard X₀ D X hO hL hX.raw hP.raw hP.energy hP.poly hX.kinetic
    hCl hs hQ4 hgap hload e v hf hguard

end SigmaModel.ChangeBudget





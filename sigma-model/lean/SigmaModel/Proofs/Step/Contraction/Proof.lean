module

public import SigmaModel.Proofs.Step.Contraction.Inputs
public import SigmaModel.Proofs.Step.Contraction.Ball
public import SigmaModel.Statements.Step.ContractAssembly
public import SigmaModel.Statements.Step.RawErrorAssembly
public import SigmaModel.Proofs.Step.Tail.SmoothSingles
public import SigmaModel.Proofs.Step.Long.Proof
public import SigmaModel.Proofs.Step.Orbit.Assembly
public import SigmaModel.Proofs.Step.SmoothSinglesAgreement.Proof
public import SigmaModel.Proofs.Exp.TorusGeometry.Proof
public import SigmaModel.Proofs.Step.NominalFold.ScaleInput

/-! Contract (L1806–L1893). The square-orbit sum is estimated on the plane, and the
gathered ball transports to all compatible periods using singleton agreement.
All other keys have large load and use the weighted long-term estimate. -/

public section

namespace SigmaModel.Contraction

open Classical

private theorem bulk_combine (hLong : MovedLong.Stmt) (hAgreement : SmoothSinglesAgreement.Stmt)
    (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ∃ C : ℝ, ∃ m : ℕ, 0 < C ∧
      ForBulk (disk := true) n Cl fun {𝕜} _ {_G _G'} _ _ _ _ r _δ _κ w X₀ D X =>
        (SinglesEq X ∧
          (∀ x Q E f N, X.T.IsTermAt r X.u x Q E f N →
            X.T'.SmoothLe r X.u' (X.T.blockOf X.g X.T' x)
              (X.T'.bondsIn (X.regionOf x Q)) (X.moved x Q E f Set.univ)
                (C * (1 + X.T.load X.M Q : ℝ)^m * N))) ∧
        (⟨0, (X₀.onPlane D).smoothSingles, 0⟩ : BulkPart 𝕜 n).Agrees X.T' w X.smoothSingles 0 := by
  have hn₂ : 2 ≤ n := by omega
  obtain ⟨C, m, hC, hl⟩ := hLong n Cl hn hCl
  have hS := (SmoothSingles.proof n Cl hn hCl).forBulk hn₂
  have hL := hl.forBulk hn₂
  have hA := hAgreement n Cl hn hCl
  have h := ForBulk.and hn₂ (ForBulk.and hn₂ hS hL (by unfold BulkMono; intros; assumption)
    (by unfold BulkMono; intros; assumption)) hA
    (by unfold BulkMono; intros; assumption) (by unfold BulkMono; intros; assumption)
  refine ⟨C, m, hC, Uniformly.mono hn₂ h ?_⟩
  intro _ _ X₀ _ _ hh 𝕜 _ G G' _ _ D X r δ κ w hO
  obtain ⟨⟨hs, hl⟩, ha⟩ := hh 𝕜 G G' D X r δ κ w hO
  exact ⟨⟨hs, fun x Q E f N ht => (hl x Q E f N ht).2⟩, ha⟩

private theorem disk_contract (hLong : MovedLong.Stmt) (hOrbit : MovedOrbit.Stmt)
    (hAgreement : SmoothSinglesAgreement.Stmt) (hLarge : LargeStep.Stmt) :
    Contract.At true := by
  intro n Cl s hn hCl hs
  let : NeZero n := ⟨by omega⟩
  let : Nonempty (Sph n) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hn₂ : 2 ≤ n := by omega
  obtain ⟨C, d, hC, hb⟩ := bulk_combine hLong hAgreement n Cl hn hCl
  obtain ⟨B, hB, ho⟩ := hOrbit n Cl hn hCl
  obtain ⟨Csize, hCsize, hSize⟩ := LoadSize.proof
  obtain ⟨Cproj, _, hProj⟩ := region_load
  obtain ⟨A, hA, hWeight⟩ := long_weight s Cproj C d hs hC
  refine ⟨441 * (Real.exp (2*s) * (A+B) + A), by positivity, ?_⟩
  have h := Uniformly.and hn₂ hb ho
    (by
      intro m m' K K' X₀ hnormal hm hK hKK hh 𝕜 _ G G' _ _ D X r δ κ w hO
      exact hh 𝕜 G G' D X r δ κ w (hO.mono hKK))
    (fun _ _ _ _ _ _ _ _ _ hh => hh)
  obtain ⟨m, L₀, P₀, h⟩ := h
  obtain ⟨P₁, hScale⟩ := hLarge n 0 Cl hn
  let L₁ := max 2 (max ⌈(16 * (40 + 4 * Csize))^2⌉₊ ⌈s*Cproj⌉₊)
  refine ⟨m, max L₀ L₁, max P₀ P₁, fun L hL σ a => ?_⟩
  have hL₁ : L₁ ≤ L := (le_max_right _ _).trans hL
  have hL₂ : 2 ≤ L := (le_max_left _ _).trans hL₁
  obtain ⟨W₀, hW₀, h⟩ := h L ((le_max_left _ _).trans hL) σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, h⟩ := h Kc hKc
  refine ⟨max K 8, hK.trans (le_max_left _ _), fun P hP => ?_⟩
  obtain ⟨H₀, h⟩ := h P ((le_max_left _ _).trans hP)
  obtain ⟨H₁, hScale⟩ := hScale P ((le_max_right _ _).trans hP) L hL₂ 20 (by norm_num)
  refine ⟨max H₀ H₁, fun H hH k hk X₀ hX => ?_⟩
  have hlarge := hScale H ((le_max_right _ _).trans hH) σ a W Kc k hk X₀ hX
  obtain ⟨ε, kv, CV, hgeom, hker, hswap⟩ := hX.kernels
  have hg := hker.grid.lawful
  have hside : L ≤ X₀.g.side := by rcases hX.side with h | h <;> omega
  have hsize : (16 * (40 + 4 * Csize))^2 ≤ (X₀.g.side : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans (hL₁.trans hside)))
  have hsproj : s * Cproj ≤ (X₀.g.side : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans (hL₁.trans hside)))
  obtain ⟨hb, ho⟩ := h H ((le_max_left _ _).trans hH) k hk X₀ hX
  intro 𝕜 _ G G' _ _ D X r δ κ w hO
  have hO' := hO.mono (le_max_left K 8)
  have hBulk := hO.2
  have hO₀ := StepData.isOver_plane hBulk hO'.scale
  obtain ⟨⟨hsX, hlX⟩, haX⟩ := hb 𝕜 G G' D X r δ κ w hO'
  obtain ⟨⟨hs₀, hl₀⟩, _⟩ := hb 𝕜 Lattice Lattice D (X₀.onPlane D) r δ κ w hO₀
  have hlargeX : X.toStepData.IsLarge 0 20 := by rw [hO.data]; exact hlarge
  have hM' : (20 : ℝ) ≤ X₀.M' := hlarge.range.2
  have hw : 4 * (X₀.M' : ℝ) + 4 ≤ w := by
    have hm := mul_le_mul_of_nonneg_right (le_max_right K 8) (Nat.cast_nonneg (α := ℝ) X₀.M')
    linarith [hO.scale]
  have hgX : X.g.IsLawful := by
    rw [hO.data]
    exact hg
  let I := mkInput (X := X) hgX hO.regular.coarse hlargeX.ratioU.1
    (hlargeX.ratioU.1.trans_le hlargeX.ratioU.2.1) hO.regular.smooth hsX hlX
  let I₀ := mkInput (X := X₀.onPlane D) hg hO₀.regular.coarse hlarge.ratioU.1
    (hlarge.ratioU.1.trans_le hlarge.ratioU.2.1) hBulk.regular.smooth hs₀ hl₀
  have hside' : X.g.side = X₀.g.side := congrArg (fun Z : StepData => Z.g.side) hO.data
  have hSideX : (16 * (40 + 4 * Csize))^2 ≤ (X.g.side : ℝ) := by rwa [hside']
  have hSprojX : s * Cproj ≤ (X.g.side : ℝ) := by rwa [hside']
  have hMX : 1 ≤ X.M := I.regular.scale_pos
  have hM'X : 1 ≤ X.M' := by exact_mod_cast (show (1 : ℝ) ≤ X.M' by linarith [hlargeX.range.2])
  have hMMX : X.M ≤ 2 * X.M' := by exact_mod_cast hlargeX.ratioM.2
  have hM₀ : 1 ≤ X₀.M := I₀.regular.scale_pos
  have hM'₀ : 1 ≤ X₀.M' := by exact_mod_cast (show (1 : ℝ) ≤ X₀.M' by linarith)
  have hMM₀ : X₀.M ≤ 2 * X₀.M' := by exact_mod_cast hlarge.ratioM.2
  have LX := mkLong I hCsize hs hA.le hlargeX hSideX hSprojX
    (fun Q => ⟨(hSize G X.T X.M Q hMX).1, (hSize G X.T X.M Q hMX).2.2.2.2⟩)
    (fun x Q => hProj 𝕜 G G' n X x Q I.lawful I.coarse hMX hM'X hMMX) hWeight
  have L₀ := mkLong I₀ hCsize hs hA.le hlarge hsize hsproj
    (fun Q => ⟨(hSize Lattice Periods.plane X₀.M Q hM₀).1,
      (hSize Lattice Periods.plane X₀.M Q hM₀).2.2.2.2⟩)
    (fun x Q => hProj 𝕜 Lattice Lattice n (X₀.onPlane D) x Q hg I₀.coarse hM₀ hM'₀ hMM₀)
    hWeight
  apply transfer_norm I LX hB.le
  intro Y
  have hball := plane_ball I₀ L₀ hBulk.regular hX.sym hB.le
    (fun x k hv hl => (ho hlarge.ratioU.1 𝕜 r hBulk.order x k.1 k.2 _ _
      (I₀.term x k hv) hl (both_affine hBulk.regular hX.sym x k)).2) (X.T'.lift Y)
  have h := torus_ball I I₀ hO.data hO.long hw haX Y hball
  simpa only [hside'] using h

end SigmaModel.Contraction

namespace SigmaModel

theorem Contract.proof_of (hJets : MovedOrbitJets.Stmt)
    (hIntegral : TorusSelectionIntegral.Stmt) : Contract.Stmt := by
  have hLong := MovedLong.proof_of CountRawTail.scaleInput
  have hOrbit := MovedOrbit.proof_of hJets
  have hAgreement := SmoothSinglesAgreement.proof_of TorusSelectionGeometry.proof hIntegral
  have h := Contraction.disk_contract hLong hOrbit hAgreement NominalFold.largeStepInput
  intro disk
  cases disk
  · exact contract_of_disk h
  · exact h

end SigmaModel


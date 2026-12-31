module

public import SigmaModel.Proofs.Step.Structure.Prepared
public import SigmaModel.Proofs.Step.Structure.Normalisation
public import SigmaModel.Proofs.Step.Structure.PlaneCovariance
public import SigmaModel.Proofs.Step.Structure.ChangeSquare
public import SigmaModel.Proofs.Step.Away.EnergyTerms
public import SigmaModel.Proofs.Step.Nominal.Closed.NominalTerms
public import SigmaModel.Proofs.Exp.CoverChanges.Closed.ExpLogDisk
public import SigmaModel.Proofs.Step.Structure.RawInput

/-! RestoreSmoothStructure: locality, covariance and normalization (L2116–L2137). -/

public section

namespace SigmaModel.StepRestoration

open Classical ExpTranslation ExpSquareSymmetry

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

private theorem restored_covariance (R : Restoration 𝕜 n)
    (K : WeightFamily 𝕜 n Lattice)
    (hSym : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (hCov : (⟨0, R.raw, K⟩ : BulkPart 𝕜 n).IsCovariant R.sym) (vol : 𝕜) :
    (R.bulk vol K).IsCovariant R.sym := by
  constructor
  · intro a Y P J V
    let E := StepSymmetry.EdgeMove.shift Periods.plane a
    have hRaw (a Y : Lattice) (P : Finset Lattice) (J : Finset (EdgeOf Lattice))
        (V : Config Lattice n) :
        R.raw (Y+a) (P.image (siteShift a)) (J.image (edgeShift a)) V =
          R.raw Y P J (fun x => V (x+a)) := (hCov.translate a Y P J V).1
    have hF (Y : Lattice) (P : Finset Lattice) (J : Finset (EdgeOf Lattice))
        (V : Config Lattice n) :
        (R.raw - R.counter) (Y+a) (P.image (siteShift a)) (J.image (edgeShift a)) V =
          (R.raw - R.counter) Y P J (fun x => V (x+a)) := by
      simp only [Pi.sub_apply, hRaw, counter_translate R hRaw]
    exact restoration_move E R K hF (restChange_translate R hRaw a)
      (fun Y => move_ball_translate a Y R.M) (fun P J V => (hCov.translate a Y P J V).2)
      Y P J V
  · intro γ hγ Y P J V
    let E := squareEdgeMove γ
    have hRaw (Y : Lattice) (P : Finset Lattice) (J : Finset (EdgeOf Lattice))
        (V : Config Lattice n) :
        R.raw (symMap γ Y) (P.image (symMap γ)) (J.image (symEdge γ)) V =
          R.raw Y P J (fun x => V (symMap γ x)) := (hCov.square γ hγ Y P J V).1
    have hF (Y : Lattice) (P : Finset Lattice) (J : Finset (EdgeOf Lattice))
        (V : Config Lattice n) :
        (R.raw - R.counter) (symMap γ Y) (P.image (symMap γ)) (J.image (symEdge γ)) V =
          (R.raw - R.counter) Y P J (fun x => V (symMap γ x)) := by
      simp only [Pi.sub_apply, hRaw, counter_square R hSym γ hγ hRaw]
    exact restoration_move E R K hF (restChange_square R hSym γ hγ hRaw)
      (fun Y => move_ball_square γ Y R.M) (fun P J V => (hCov.square γ hγ Y P J V).2)
      Y P J V

private theorem structure_at [Nonempty (Sph n)] {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (hn : 2 ≤ n)
    (X₀ : StepData) (D : BulkPart 𝕜 n) (X : StepOn 𝕜 n G G') {r : ℕ} {w : ℝ}
    (hP : Prepared X₀ D X r w) (e v : Amb n) (hf : IsFrame e v) :
    let R := X₀.restoration D hf
    (R.smoothOn X.T' X.smoothOut).IsLocal X.T' r X₀.u' ∧
      (X₀.nextBulk D hf).IsCovariant X₀.sym ∧ (X₀.nextBulk D hf).smooth.IsNormalised := by
  let R := X₀.restoration D hf
  obtain ⟨⟨N,hc⟩, he, hp⟩ := hP.counter e v hf
  have hr := (TermFamily.isRegular_iff _).mp hP.plane.smooth |>.2.1
  have ht := (TermFamily.isRegular_iff _).mp hP.raw.smooth |>.2.1
  have hC := (TermFamily.isRegular_iff _).mp hc |>.2.1
  exact ⟨smoothOn_local R X.T' hP.threshold le_rfl ht hc,
    restored_covariance R (X₀.onPlane D).coverOut hP.sym hP.raw.cov _,
    smooth_normalised R hn hP.order.1 hP.threshold hP.radius hP.sym hr hC he hp⟩

end SigmaModel.StepRestoration

namespace SigmaModel

theorem RestoreSmoothStructure.proof : RestoreSmoothStructure.Stmt := by
  have hRaw := StepRestoration.raw_structure
  intro n Cl hn hCl
  let : NeZero n := ⟨by omega⟩
  let : Nonempty (Sph n) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  refine Uniformly.mono (by omega)
    (StepRestoration.prepared ExpLogDisk.proof hRaw EnergyTerms.proof NominalTerms.proof
      n Cl hn hCl) ?_
  intro _ _ X₀ _ _ H 𝕜 _ G G' _ _ D X r δ κ w hO e v hf
  exact StepRestoration.structure_at (by omega) X₀ D X (H 𝕜 G G' D X r δ κ w hO) e v hf

end SigmaModel

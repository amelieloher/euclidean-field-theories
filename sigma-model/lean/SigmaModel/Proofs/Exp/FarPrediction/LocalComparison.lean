module

public import SigmaModel.Proofs.Exp.FarPrediction.LocalAffine
public import SigmaModel.Proofs.Exp.FarPrediction.StepAlgebra
public import SigmaModel.Proofs.Exp.FarPrediction.WindowMean
public import SigmaModel.Proofs.Exp.FarPrediction.RadialPrediction

/-! The local quadratic prediction comparison (L1378–L1395). -/

public section

namespace SigmaModel.FarPrediction

open LiftFlatProof ExpCentreMean ObsFold
open scoped Matrix

@[expose] def meanConstant (R : ℝ) : ℝ :=
  65537 * (R * (131072 * (R * (R * (R + 1) + 1))) + R ^ 2 + (R + 1))

@[expose] def muConstant (R : ℝ) : ℝ := meanConstant R + 65537 * (R + 1)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G') (o : G')

open Classical in
theorem comparison_local {m : ℕ} (A : Fin m → G' → Skew n)
    {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag) (hc : X.T.IsCoarse X.g X.T')
    (ha : X.O.avg = X.g.avg)
    (hc₀ : X.S.c₀ ≤ 1)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hf : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    {x : G} (hx : x ∈ X.free s.B s.m) (ho : X.T.blockOf X.g X.T' x = o)
    {R δ τ Cchart : ℝ} (hR : 1 ≤ R) (hδ : 0 ≤ δ) (hdsmall : δ ≤ 1)
    (hdw : (R + 1) * δ ≤ 1) (hμsmall : muConstant R * δ ≤ 1 / 16)
    (hτ : 0 ≤ τ) (hτsmall : (4 + 4 * R) * τ ≤ δ ^ 2)
    (hChart : ∀ {e : (Fin m → ℝ) → Sph n} {w : (Fin m → ℝ) → Amb n} {a b : ℝ},
      b ≤ 1 / 16 → PointJets 8 0 a (fun z => (e z : Amb n)) → PointJets 8 0 b w →
      (∀ z, inner ℝ (e z : Amb n) (w z) = 0) →
      PointJets 8 0 (Cchart * a * b ^ 2)
        (fun z => (chartSpin (e z) (w z) : Amb n) - ((e z : Amb n) + w z)))
    (halg : FoldedAlgebra (X.O.fold X.T X.T') X.S.c₀ X.T X.T')
    (hcutRoot : AbsBound X.ker.root)
    (hFull : StepRowBudgets R (X.O.fold X.T X.T'))
    (hCut : StepRowBudgets R X.ker)
    (hErr : StepRowErrors τ (X.O.fold X.T X.T') X.ker)
    (hP : RowBudget X.ker.pred R) (hMass : ∀ x, (∑' Y, X.ker.pred x Y) = 1)
    (hPrec : ∀ y j, X.prec y j = X.prec j y)
    (hC : ∑ y ∈ X.free s.B s.m, |X.covK s.B s.m x y| ≤ R)
    (hDef : ∑ y ∈ X.free s.B s.m,
      |windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0 y x| ≤ δ ^ 2)
    (hDr : ∀ h ∈ X.rows s.B s.m, ∑ y ∈ X.free s.B s.m, |X.rowK h y| ≤ R)
    (hDc : ∀ y ∈ X.free s.B s.m, ∑ h ∈ X.rows s.B s.m, |X.rowK h y| ≤ R)
    (hV : FieldJets (fun Y z => (localField X o (F := Sph n) (rotateSpins A z s.V) Y : Amb n)) 1 1)
    (hrel : FieldJets (fun Y z => (localField X o (F := Sph n) (rotateSpins A z s.V) Y : Amb n) -
      (rotateSpins A z s.V o : Amb n)) 2 δ) :
    PointJets 8 (0 : Fin m → ℝ)
      ((Cchart * (muConstant R) ^ 2 + meanConstant R + R * 32768) * δ ^ 2)
      (fun z => (X.predicted {s with V := rotateSpins A z s.V} x : Amb n) -
        act X.ker.pred (fun Y => (localField X o (F := Sph n) (rotateSpins A z s.V) Y : Amb n)) x) ∧
    ‖X.mu s x‖ ≤ 1 / 16 := by
  let S := X.free s.B s.m
  let Q := X.rows s.B s.m
  let v (Y : G') (z : Fin m → ℝ) : Amb n :=
    localField X o (F := Sph n) (rotateSpins A z s.V) Y
  let p (y : G) (z : Fin m → ℝ) := X.parent (localField X o (rotateSpins A z s.V)) y
  let t (y : G) (z : Fin m → ℝ) : Amb n := p y z
  let e (z : Fin m → ℝ) : Sph n := rotateSpins A z s.V o
  let w (y : G) (z : Fin m → ℝ) := t y z - act X.ker.pred (fun Y => v Y z) y
  let F (h : RowOf G ⊕ G') (z : Fin m → ℝ) := X.affine {s with V := rotateSpins A z s.V} h
  have hR₀ : 0 ≤ R := by linarith
  have hkeep : keepBlock X o o := by
    refine ⟨0, map_zero _, ?_⟩
    simp [euclNorm]
    positivity
  have hep (z : Fin m → ℝ) : p x z = e z := by
    simp [p, e, StepOn.parent, ho, localField, hkeep]
  have ht : FieldJets t 1 1 := hV.reindex (X.T.blockOf X.g X.T')
  have hp : ∀ y z, PointJets 8 z 1 (fun z => (p y z : Amb n)) := ht.global
  have htRel : FieldJets (fun y z => t y z - (e z : Amb n)) 2 δ :=
    hrel.reindex (X.T.blockOf X.g X.T')
  have hw : FieldJets w (2 * (R + 1)) ((R + 1) * δ) := by
    have h := htRel.sub (hrel.rowMap (by norm_num) hR₀ hP)
    have heq (y : G) (z : Fin m → ℝ) :
        t y z - (e z : Amb n) - act X.ker.pred (fun Y => v Y z - (e z : Amb n)) y =
          w y z := by
      have hv' (Y : G') : ‖v Y z‖ ≤ 1 := by
        simpa only [norm_iteratedFDeriv_zero] using (hV.global Y z).bound 0 (by omega)
      have hsub := congrFun (act_sub halg.pred hv'
        (show ∀ _ : G', ‖(e z : Amb n)‖ ≤ 1 by intro; simp)) y
      change act X.ker.pred (fun Y => v Y z - (e z : Amb n)) y =
        act X.ker.pred (fun Y => v Y z) y - act X.ker.pred (fun _ => (e z : Amb n)) y at hsub
      rw [hsub, congrFun (act_constant hP hMass (e z : Amb n)) y]
      dsimp [w]
      abel
    exact (h.congr heq).weaken (by ring_nf; exact le_rfl) (by ring_nf; exact le_rfl)
  have hwval (z : Fin m → ℝ) (y : G) : ‖w y z‖ ≤ 2 * (R + 1) := by
    simpa only [norm_iteratedFDeriv_zero] using (hw.global y z).bound 0 (by omega)
  have hfullCancel (h : RowOf G ⊕ G') (z : Fin m → ℝ) :
      affinePath X.T X.T' X.S.c₀ (X.O.fold X.T X.T') t v h z =
        signedPath X.T X.S.c₀ (X.O.fold X.T X.T') w h z := by
    have htv (y : G) : ‖t y z‖ ≤ 1 := by
      simpa only [norm_iteratedFDeriv_zero] using (ht.global y z).bound 0 (by omega)
    have hvv (Y : G') : ‖v Y z‖ ≤ 1 := by
      simpa only [norm_iteratedFDeriv_zero] using (hV.global Y z).bound 0 (by omega)
    have hq : act (X.O.fold X.T X.T').avg (fun y => t y z) = fun Y => v Y z := by
      change act (foldKernel X.T'.lift X.T.proj X.O.avg) (fun y => t y z) = _
      rw [ha]
      exact avg_parent_act X.T X.T' X.g hg hc (fun Y => v Y z)
    exact affine_path_cancel X.T X.T' X.S.c₀ _ halg.exactStep halg.root halg.root'
      halg.M halg.M' halg.pred halg.avg t v z zero_le_one hvv htv hq h
  have herr := affine_path_compare X.T X.T' ht hV hw zero_le_one
    (by positivity : 0 ≤ 2 * (R + 1)) hR hτ hc₀ hFull hCut hErr rfl hfullCancel
  have hF (y : G) (hy : y ∈ S) (hCy : X.covK s.B s.m x y ≠ 0)
      (h : RowOf G ⊕ G') (hh : h ∈ Q) (hD : X.rowK h y ≠ 0) :
      PointJets 8 0 (δ ^ 2) (fun z => F h z - ∑ j ∈ S, X.rowK h j • w j z) := by
    have hn := row_near_centre X s hg.lawful hc ha hM ho hCy hD
    have heq (z : Fin m → ℝ) : F h z - ∑ j ∈ S, X.rowK h j • w j z =
        affinePath X.T X.T' X.S.c₀ X.ker t v h z - signedPath X.T X.S.c₀ X.ker w h z := by
      have hs := local_signed_row X s o hg.lawful hc ha hB hf hM hcutRoot w z (hwval z) hn
      have he := local_affine X {s with V := rotateSpins A z s.V} o hg hc ha hB hf hM hh hn
      change F h z = affinePath X.T X.T' X.S.c₀ X.ker t v h z at he
      change signedPath X.T X.S.c₀ X.ker w h z = ∑ j ∈ S, X.rowK h j • w j z at hs
      rw [he, hs]
    have h' := herr.atZero h
    change PointJets 8 0 _ (fun z => affinePath X.T X.T' X.S.c₀ X.ker t v h z -
      signedPath X.T X.S.c₀ X.ker w h z) at h'
    rw [← funext heq] at h'
    apply h'.weaken
    calc
      _ ≤ τ * 2 + (2 + 4 * R) * τ := by
        rw [mul_one]
        gcongr
        linarith only [hdw]
      _ = (4 + 4 * R) * τ := by ring
      _ ≤ _ := hτsmall
  have hpRel (y : G) : PointJets 8 0 δ (fun z => (p y z : Amb n) - p x z) := by
    have he : (fun z => (p y z : Amb n) - p x z) = fun z => t y z - (e z : Amb n) := by
      funext z
      rw [hep]
    rw [he]
    exact htRel.atZero y
  have hμ := window_mean_error S Q X.prec X.T.dist X.rowK X.range hx hPrec p F w
    (U := 1) (B := (R + 1) * δ) (δ := δ) (K := R) (H := R) (ε := δ ^ 2) (η := δ ^ 2)
    zero_le_one (by positivity) hδ hR₀ hR₀ (sq_nonneg _) (sq_nonneg _)
    (fun y _ => hp y 0) (fun y _ _ => hpRel y) (fun y _ => hw.atZero y)
    hC hDef hDr hDc (fun y _ hy j _ => local_gram X s o hg.lawful hc ha hB hf hM ho hy j)
    hF
  let μ (z : Fin m → ℝ) := X.mu {s with V := rotateSpins A z s.V} x
  have heμ (z : Fin m → ℝ) :
      μ z = -tang (p x z : Amb n) (∑ y ∈ S, X.covK s.B s.m x y •
        tang (p y z : Amb n) (∑ h ∈ Q, X.rowK h y • F h z)) :=
    mu_local_formula X {s with V := rotateSpins A z s.V} o hg.lawful hc hM hx ho
  have hδ₂ : δ ^ 2 ≤ δ := by nlinarith
  have hμerr : PointJets 8 0 (meanConstant R * δ ^ 2)
      (fun z => μ z + tang (p x z : Amb n) (w x z)) := by
    simp_rw [heμ]
    apply hμ.weaken
    have hsmall : R * ((R + 1) * δ) + δ ^ 2 ≤ (R * (R + 1) + 1) * δ := by
      linarith only [hδ₂]
    have hsmall' : (R + 1) * δ ≤ R + 1 :=
      mul_le_of_le_one_right (by positivity) hdsmall
    calc
      _ ≤ 65537 * (R * (131072 * (R * ((R * (R + 1) + 1) * δ)) * δ) +
          R * (R * δ ^ 2) + δ ^ 2 * (R + 1)) := by
        norm_num
        gcongr
      _ = _ := by unfold meanConstant; ring
  have htangent := jet_tang (hp x 0) (hw.atZero x)
  have hμB : PointJets 8 0 (muConstant R * δ) μ := by
    have h := hμerr.sub htangent
    have he : (fun z => (μ z + tang (p x z : Amb n) (w x z)) -
        tang (p x z : Amb n) (w x z)) = μ := by funext z; abel
    rw [he] at h
    have hmc : 0 ≤ meanConstant R := by unfold meanConstant; positivity
    refine h.weaken ?_
    calc
      _ ≤ meanConstant R * δ + (1 + 65536 * (1 : ℝ) ^ 2) * ((R + 1) * δ) := by gcongr
      _ = _ := by unfold muConstant; ring
  have htan (z : Fin m → ℝ) : inner ℝ (p x z : Amb n) (μ z) = 0 := by
    rw [heμ]
    simp [tang, inner_sub_right, inner_smul_right]
  have hchart := hChart hμsmall (hp x 0) hμB htan
  have hrad := radial_predictor_error x halg.pred hP hMass hR₀ hδ
    (fun Y z => localField X o (F := Sph n) (rotateSpins A z s.V) Y) (p x) (hp x) (by
      have he : (fun Y z => v Y z - (p x z : Amb n)) =
          fun Y z => v Y z - (e z : Amb n) := by funext Y z; rw [hep]
      rw [he]
      exact hrel)
  have h := (hchart.add hμerr).add hrad
  have heq : (fun z => ((chartSpin (p x z) (μ z) : Amb n) - ((p x z : Amb n) + μ z) +
      (μ z + tang (p x z : Amb n) (w x z))) +
      ((p x z : Amb n) - act X.ker.pred (fun Y => v Y z) x -
        tang (p x z : Amb n) ((p x z : Amb n) - act X.ker.pred (fun Y => v Y z) x))) =
      fun z => (X.predicted {s with V := rotateSpins A z s.V} x : Amb n) -
        act X.ker.pred (fun Y => v Y z) x := by
    funext z
    have hp' : p x z = X.parent (rotateSpins A z s.V) x := by
      rw [hep]
      simp [e, StepOn.parent, ho]
    simp only [w, t, StepOn.predicted, μ, hp']
    abel
  change PointJets 8 0 _ (fun z => ((chartSpin (p x z) (μ z) : Amb n) -
    ((p x z : Amb n) + μ z) + (μ z + tang (p x z : Amb n) (w x z))) +
    ((p x z : Amb n) - act X.ker.pred (fun Y => v Y z) x -
      tang (p x z : Amb n) ((p x z : Amb n) - act X.ker.pred (fun Y => v Y z) x))) at h
  rw [heq] at h
  refine ⟨h.weaken (by ring_nf; exact le_rfl), ?_⟩
  have hzero : rotateSpins A 0 s.V = s.V := by
    funext Y
    apply Subtype.ext
    exact rotatedSpin_zero A s.V Y
  have hval := hμB.bound 0 (by omega)
  rw [norm_iteratedFDeriv_zero] at hval
  simp only [μ, hzero] at hval
  exact hval.trans hμsmall

end SigmaModel.FarPrediction

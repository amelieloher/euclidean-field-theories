module

public import SigmaModel.Statements.Stiff.RegularBounds
public import SigmaModel.Proofs.Stiff.RegularSize.GeometrySetup
public import SigmaModel.Proofs.Stiff.RegularSize.IncomingJets
public import SigmaModel.Proofs.Stiff.RegularSize.PureBudget
public import SigmaModel.Proofs.Stiff.RegularSize.RegularMoments
public import SigmaModel.Proofs.Stiff.RegularSize.FieldSize
public import SigmaModel.Proofs.Stiff.RegularSize.Profiles

/-! # RegularSizeEstimate (P2:L2625–2668, P2:L2679–2706)

The top derivative retains its side dependence through the wall estimate.
-/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff ConditionalTaylor SigmaModel.Pred
open scoped NNReal

private theorem decay_mono {a b : ℝ} (h : a ≤ b) (r : ℕ) :
    Real.exp (-b*r) ≤ Real.exp (-a*r) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _))

private theorem sum_cap {A : ℕ → ℝ} {k : ℕ} (hk : k ≤ 8) :
    A k ≤ 1 + ∑ j ∈ Finset.range 9, |A j| :=
  ((le_abs_self _).trans (Finset.single_le_sum (s := Finset.range 9) (fun j _ => abs_nonneg (A j))
    (Finset.mem_range.mpr (by omega)))).trans (by linarith)

private theorem subradius_inverse {t u b : ℝ} (ht : 0 < t) (htu : t ≤ u) (hb : (t^2)⁻¹ ≤ b) :
    (u^2)⁻¹ ≤ b :=
  (inv_anti₀ (sq_pos_of_pos ht) (pow_le_pow_left₀ ht.le htu 2)).trans hb

private theorem absorb_size_budget
    {D C t Cref top p lo cf Cq mid high leaf e : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e) :
    D*(Cref + (top+p*(lo+cf*t)) + Cq + t + mid + high*(leaf*t)) + C*t ≤
      (D*(Cref+p*lo+Cq+mid)+1) + D*top +
        (D*(p*cf+1+high*leaf)+C+1)*t + e := by
  have h : 0 ≤ 1+t+e := by positivity
  convert le_add_of_nonneg_right (a := D*(Cref+(top+p*(lo+cf*t))+Cq+t+mid+high*(leaf*t))+C*t)
    h using 1
  ring

/-- The regular size estimate on irregular grids. -/
theorem proof : RegularSizeEstimate.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh
  obtain ⟨⟨trunc₀, radial₀, wallCut⟩, hprofiles⟩ := auxiliary_profiles
  obtain ⟨K, hKa, hKB, hKχ, hKr, Lg, τg, hLg, hτg, _, hGrad, hGeo⟩ :=
    base_geometry ha hB trunc₀
  obtain ⟨r₀, η₀, hr₀, hη₀, hRef⟩ := prepare_reference_jets d hd hc hB ha trunc₀
  obtain ⟨s, hs, hT⟩ := ConditionalTaylor.proof d hd c B a hc hB ha trunc₀
  obtain ⟨γ, r, R, hγ, hr, hR, hWall⟩ :=
    prepare_wall_fields d hd φ hφ hc hB ha hvh trunc₀ radial₀
  let η := min (min r (min a vh)/16) (min (K.r/32) (min s (min r₀ η₀)))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηWall : η ≤ min r (min a vh)/16 := min_le_left _ _
  have hηK : η ≤ K.r/32 := (min_le_right _ _).trans (min_le_left _ _)
  have hηs : η ≤ s := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηr₀ : η ≤ r₀ := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηη₀ : η ≤ η₀ := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let r' := min η (min r (Real.sqrt (γ/(2*(R+1)))))
  let rate₀ := min a (r'/32)
  have hr' : 0 < r' := by dsimp [r']; positivity
  refine ⟨rate₀, lt_min ha (by positivity), ?_⟩
  intro rate hrate hrate₀ csp hcsp _hratesp
  have hra : rate ≤ a := hrate₀.trans (min_le_left _ _)
  have hrr' : rate ≤ r'/32 := hrate₀.trans (min_le_right _ _)
  have hrη : rate ≤ η := hrr'.trans ((div_le_self hr'.le (by norm_num)).trans (min_le_left _ _))
  obtain ⟨Lr, hLr, hRef⟩ := hRef csp hcsp
  obtain ⟨Lt, _, hT⟩ := hT csp hcsp
  obtain ⟨Lw, _, hWall⟩ := hWall η hη hηWall csp hcsp
  obtain ⟨Ctop₀, hCtop, hPure⟩ := incoming_pure_budget d hKr hcsp
  let degrees := {k : ℕ // 1 ≤ k ∧ k ≤ 8}
  have hsize (k : degrees) := size_from_field_budgets d k.val hd k.property.1 k.property.2 hrate
  have hquad (k : degrees) := spinQuadratic_jet_size (d+1) k.val k.property.1 ha
  choose Ca hCa hA using hsize
  choose Cq hCq hQ using hquad
  let Ab (k : ℕ) := if h : 1 ≤ k ∧ k ≤ 8 then Ca ⟨k,h⟩ else 0
  let Qb (k : ℕ) := if h : 1 ≤ k ∧ k ≤ 8 then Cq ⟨k,h⟩ else 0
  let Ca₀ := 1 + ∑ k ∈ Finset.range 9, |Ab k|
  let Cq₀ := (1+B) * (1 + ∑ k ∈ Finset.range 9, |Qb k|)
  let DD := (((d+1 : ℕ) : ℝ)^8)
  have hDD : 0 < DD := by dsimp [DD]; positivity
  have hCa₀ : 0 < Ca₀ := by dsimp [Ca₀]; positivity
  have hCq₀ : 0 < Cq₀ := by dsimp [Cq₀]; positivity
  let L₀ := Lg+Lr+Lt+Lw+⌈112*K.a/csp⌉₊
  refine ⟨DD*Ctop₀, by positivity, L₀, by dsimp [L₀]; omega, ?_⟩
  intro L hL hLc m hm₄ hm₈ lower hlo
  have hL₁ : 1 ≤ L := by dsimp [L₀] at hL; omega
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hLbig : 112*K.a ≤ L*csp := by
    apply (div_le_iff₀ hcsp).mp
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (show ⌈112*K.a/csp⌉₊ ≤ L by dsimp [L₀] at hL; omega)
  obtain ⟨Cpure, hCpure, hPure⟩ := hPure L hL₁ hLc hLbig
  obtain ⟨Cgeom, hCgeom, hGeom⟩ := regular_moment_order d hKr L
  obtain ⟨Cref, Cquad, τref, hCref, hCquad, hτref, hτref', hRef⟩ :=
    hRef L (by dsimp [L₀] at hL; omega) hLc
  let S := ((L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum (η/2)
  let Q := 1+((L : ℝ)+1)^2*DriftHighPrediction.latticeExpSum (r'/32)
  let P := (d : ℝ)^2 * (2/(γ/(L : ℝ)^2)) * Real.exp (2*r') * Q^2
  let H := 17*(16 : ℝ)^24*(max 1 P)^15
  let Dlo := 1 + ∑ j ∈ Finset.Ico 4 m, |lower j|
  let Gexp := Real.exp (2*(K.r/8))
  let Low₀ := 2*(Cref+Cgeom*(Gexp*(1+Dlo)))*(1+S)
  let Low := Low₀+1
  let Clower := DD*(2*Cref*(1+S)+Cpure*Dlo+Cq₀+H*(max 1 Low)^16)+1
  have hS : 0 ≤ S := mul_nonneg (sq_nonneg _)
    (DriftHighPrediction.latticeExpSum_pos (by positivity)).le
  have hH : 0 < H := by dsimp [H]; positivity
  have hDlo : 0 < Dlo := by dsimp [Dlo]; positivity
  have hLow : 0 < Low := by dsimp [Low, Low₀, Gexp]; positivity
  have hClower : 0 < Clower := by dsimp [Clower]; positivity
  refine ⟨Clower, hClower, ?_⟩
  intro M hM hMl M' p Cc ac Cschur hM' hp hCc hac hCschur trunc radial
  let Dall := 1 + ∑ j ∈ Finset.range 9, |M j|
  have hDall : 0 < Dall := by dsimp [Dall]; positivity
  let All₀ := 2*(Cref+Cgeom*(Gexp*(1+Dall)))*(1+S)
  let All := All₀+1
  have hAll : 0 < All := by dsimp [All,All₀,Gexp]; positivity
  obtain ⟨Cf, hCf, hFine⟩ := remainder_fine_order_bounds (d+1) (by omega)
    hcsp (hM 4) hB (M' := M')
  obtain ⟨CT, τt, hCT, hτt, _, hTaylorLaw⟩ := hT L (by dsimp [L₀] at hL; omega) hLc
    Dall M' hDall hM'
  obtain ⟨T, τw, σw, hT, hτw, hτw', hσw, hσw', hWall⟩ :=
    hWall L (by dsimp [L₀] at hL; omega) hLc M hM M' p Cc ac hM' hp hCc hac
  let leaf := CT+2*Cquad*T*S+1
  let Cbullet := DD*(Cpure*Cf+1+H*(max 1 All)^15*leaf) + Ca₀*Cschur + 1
  let τ₀ := min τw (min τg (min τt (min τref (min Cf⁻¹ (L : ℝ)⁻¹))))
  have hτ₀w : τ₀ ≤ τw := min_le_left _ _
  have hτ₀g : τ₀ ≤ τg := (min_le_right _ _).trans (min_le_left _ _)
  have hτ₀t : τ₀ ≤ τt := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ₀ref : τ₀ ≤ τref := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτ₀f : τ₀ ≤ Cf⁻¹ := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hτ₀L : τ₀ ≤ (L : ℝ)⁻¹ := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hleaf : 0 < leaf := by dsimp [leaf]; positivity
  have hCbullet : 0 < Cbullet := by dsimp [Cbullet]; positivity
  refine ⟨Cbullet, τ₀, σw, hCbullet, ?_, hσw, hσw', ?_⟩
  · exact lt_min hτw (lt_min hτg (lt_min hτt (lt_min hτref
      (lt_min (inv_pos.mpr hCf) (inv_pos.mpr hLpos)))))
  intro tests hv hrad j Ader Ch ch hCh hch
  obtain ⟨penCut⟩ := hprofiles tests.σ hrad.2.2.1
  obtain ⟨b₀, hb₀, N₀, hWall⟩ := hWall tests hv (radii_mono hrad hτ₀w le_rfl)
    penCut wallCut j Ader Ch ch hCh hch
  refine ⟨b₀, 1, 1, hb₀, one_pos, one_pos, ?_⟩
  intro g hgL D hDφ hDt _ _ hb hD θ hθ _hθ₂ hreg K' _hscalar hKS k hk hkm V hV I v hv
  have hk₈ : k ≤ 8 := by omega
  let D₁ := withProfiles D trunc₀ radial₀ (hDt.symm ▸ penCut) wallCut
  have hD₁ : D₁.Input c B a csp M' p Cc ac Ch ch vh M Ader j := hD
  have hg := hD.1
  have hD₁t : D₁.tests = tests := hDt
  have hD₁φ : D₁.φ = φ := hDφ
  have hpen : HEq D₁.penCut penCut := by
    unfold D₁ withProfiles
    cases hDt
    rfl
  obtain ⟨hsupport, hWall⟩ :=
    hWall g hgL D₁ hD₁φ hD₁t rfl rfl hpen rfl hb hD₁
  have hV₂ : V ∈ chart (2*D₁.tests.τ) := by
    exact hDt.symm ▸ (fun e => (hV e).trans (by linarith [hrad.1]))
  have hV₂' : V ∈ chart (2*tests.τ) := hD₁t ▸ hV₂
  obtain ⟨hcentre, E, hE, hfields⟩ := hWall V hV₂'
  have ht : 0 < D₁.tests.τ := hD₁t ▸ hrad.1
  have ht₀ : D₁.tests.τ ≤ τ₀ := hD₁t ▸ hrad.2.1
  have ht₁ : D₁.tests.τ < 1 := (ht₀.trans hτ₀w).trans_lt hτw'
  have hCfτ : Cf*D₁.tests.τ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (ht₀.trans hτ₀f) hCf.le
    rwa [mul_inv_cancel₀ hCf.ne'] at h
  have hTasy : D₁.tests.τ ≤ τt := ht₀.trans hτ₀t
  have hRasy : D₁.tests.τ ≤ τref := ht₀.trans hτ₀ref
  have hLK : D₁.tests.τ ≤ (L : ℝ)⁻¹ := ht₀.trans hτ₀L
  have hDInput := hD₁
  obtain ⟨_, hφ₁, _, hPrec, hQuad, hSt, hbτ, _⟩ := hDInput
  have hconst : StepRegular D₁.tests.τ csp D₁.b (fun _ => Dall) M' p
      D₁.incoming.U D₁.incoming.K := by
    refine ⟨hSt.1, hSt.2.1, hSt.2.2.1, fun k hk hk₈ I v hv q hq => ?_⟩
    obtain ⟨h₁, h₂⟩ := hSt.2.2.2 k hk hk₈ I v hv q hq
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (sum_cap (show max 4 k ≤ 8 by omega))
      (Real.exp_nonneg _)), h₂⟩
  have hTaylor := hTaylorLaw g hgL hg D₁ hφ₁ rfl ht hTasy hbτ hPrec hQuad p hconst
  have href := hRef g hgL hg D₁ hφ₁ rfl ht hRasy hbτ (subradius_inverse ht hRasy hbτ)
    hPrec hQuad V hV₂ E hE
  have hLgD : Lg ≤ g.L := by rw [hgL]; dsimp [L₀] at hL; omega
  have hL10 : 10 ≤ g.L := hLg.trans hLgD
  let G : Geo K d :=
    ⟨g, D₁, V, E, hg, hL10, hGrad g.L hLgD,
      hφ₁, hKχ.symm, ht, hGeo D₁.tests.τ (ht₀.trans hτ₀g),
      hPrec.2.2.2.2.1, by rw [hKa,hKB]; exact hPrec.2.2.2.2.2, hV₂, hE⟩
  let F := remainder D₁.incoming.K D₁.incoming.U
  obtain ⟨hF,hrot,hfine⟩ := hFine g.fine ht ht₁.le D₁.incoming.U D₁.incoming.K M rfl hSt hQuad.2.2.2
  have hpredict (x) : g.predict D₁.φ D₁.incoming.K V x ≠ 0 := G.PV0_ne x
  have hW := ambient_regular_smooth D₁ hV₂ hpredict hE ht ht₁ hSt.1 (fun V' hV' E' hE' z => by
    obtain ⟨h₁,h₂,_⟩ := hTaylor V' hV' E' hE'
    let q : Config g.X (d+1) := fun x => ⟨D₁.q V' E' z x, by simpa using h₁ z x⟩
    obtain ⟨hq, hmean⟩ := h₂ z q (fun _ => rfl)
    exact ⟨q, fun _ => rfl, hq, fun Y =>
      norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 3/4).trans (hmean Y))⟩)
  have hTay : ∀ z l, 1 ≤ l → l ≤ 3 → ∀ (I : Fin l → g.X ⊕ g.Y)
      (v : Fin l → Amb d × Amb (d+1)), (∃ i, (I i).isLeft) →
        (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
      |conditionalJet (conditionalRemainder D₁ V E) V z I v| ≤
        CT*D₁.tests.τ * Real.exp (-η * diameter (blockLabel g ∘ I)) := by
    intro z l hl hl₃ I v hi hv
    have h := (hTaylor V hV₂ E hE).2.2 z l hl (by omega) I v hi hv
    have ht' : D₁.tests.τ^(4-l) ≤ D₁.tests.τ := by
      rw [show 4-l = ((4-l)-1)+1 by omega, pow_succ]
      exact mul_le_of_le_one_left ht.le (pow_le_one₀ ht.le ht₁.le)
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left ht' hCT.le)
      (decay_mono hηs _) (Real.exp_nonneg _) (by positivity))
  let bare := Ctop₀*M m*(L : ℝ)^(3-(m : ℤ)) + Cpure*(Dlo+Cf*D₁.tests.τ)
  have hbare : 0 ≤ bare := by
    dsimp only [bare]
    exact add_nonneg (mul_nonneg (mul_nonneg hCtop.le (hM m).le) (zpow_nonneg hLpos.le _))
      (mul_nonneg hCpure.le (add_nonneg hDlo.le (mul_nonneg hCf.le ht.le)))
  have hlowM (l : ℕ) (hl : 4 ≤ l) (hlm : l < m) : M l ≤ Dlo := by
    rw [hMl l hl hlm]
    exact ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (lower j))
      (Finset.mem_Ico.mpr ⟨hl,hlm⟩))).trans (by dsimp [Dlo]; linarith)
  have hbarejet (I : Fin k → g.Y) (v : Fin k → Amb (d+1)) (hv : ∀ i, ‖v i‖ ≤ 1)
      (z : EuclidCoords g.X d) :
      |conditionalJet (D₁.spinLift V E (fun r => F r.1)) V z (Sum.inr ∘ I) (fun i => (0,v i))| ≤
        bare * Real.exp (-rate * diameter I) := by
    have hGV (e) : chord G.V e ≤ G.τ := by
      change chord V e ≤ D₁.tests.τ
      rw [hD₁t]
      exact (hV e).le
    have nh := hPure G hgL hLK hGV m hm₄ hm₈ F hF hrot (M m)
      (Dlo+Cf*D₁.tests.τ) (hM m).le (by positivity)
      (fun q hq Z u hu => by
        have hl := hfine q hq m (by omega) hm₈ Z u hu
        simpa only [ite_eq_right (show ¬ m < 4 by omega)] using hl)
      (fun q hq l hl hlm Z u hu => by
        have hh := hfine q hq l hl (by omega) Z u hu
        by_cases h : l < 4
        · simp only [ite_eq_left h] at hh
          exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hDlo.le)
            (Real.exp_nonneg _))
        · simp only [ite_eq_right h] at hh
          exact hh.trans (mul_le_mul ((hlowM l (by omega) hlm).trans
              (le_add_of_nonneg_right (by positivity)))
            (decay_mono (by linarith : csp/8 ≤ csp) _) (Real.exp_nonneg _) (by positivity)))
      k hk hkm I v hv z
    exact nh.trans (mul_le_mul_of_nonneg_left (decay_mono (hrη.trans hηK) _) hbare)
  have hQb (I : Fin k → g.Y) (v : Fin k → Amb (d+1)) (hv : ∀ i, ‖v i‖ ≤ 1) :
      |jet (spinQuadratic (GridSchur g D₁.φ D₁.incoming.K)) V I v| ≤
        Cq₀ * Real.exp (-rate * diameter I) := by
    let l : degrees := ⟨k,hk,hk₈⟩
    have hC : Cq l ≤ 1 + ∑ k ∈ Finset.range 9, |Qb k| := by
      simpa only [Qb, dite_eq_left (show 1 ≤ k ∧ k ≤ 8 from ⟨hk,hk₈⟩)]
        using sum_cap (A := Qb) hk₈
    exact (hQ l g.coarse _ (1+B) (by positivity)
      (schur_entry_bound hφ₁ hB.le hPrec.2.2.2.2.2) V I v hv).trans
      (mul_le_mul ((mul_le_mul_of_nonneg_right hC (by positivity)).trans_eq (by dsimp [Cq₀]; ring))
        (decay_mono hra _) (Real.exp_nonneg _) hCq₀.le)
  have hMoment (n : ℕ) (hn : N₀ ≤ n) (l : ℕ) (hl : 1 ≤ l) (hlk : l ≤ k)
      (I : Fin l → g.X ⊕ g.Y) (v : Fin l → Amb d × Amb (d+1))
      (hv : ∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) := by
    have hfield := hfields n hn
    refine mixed_budgets_at_field (A₁ := All₀) (A₂ := Low₀)
      D₁ V E n hk hk₈ hCquad.le hCT.le hT.le ht ht₁.le
      hηη₀ hV₂ hpredict hE hfield href hW hTay ?_ l hl hlk I v hv
    intro l hl hlk I v hv
    have hfine' (A : ℝ) (hA : 0 ≤ A)
        (hbound : ∀ j, 4 ≤ j → j ≤ l → M j ≤ A) :=
      hGeom G hgL l hl (hlk.trans hk₈) I v hv hCref.le
        (show 0 ≤ Gexp*(1+A) by positivity) hηr₀ hηK hηr₀ href hfield.moments hW hF
        (fun q hq j hj hjl Z u hu => by
          have h := hfine q hq j hj (hjl.trans (hlk.trans hk₈)) Z u hu
          have hX : 0 ≤ (if j < 4 then Cf*D₁.tests.τ else M j) := by
            split
            · exact mul_nonneg hCf.le ht.le
            · exact (hM j).le
          have hscale : K.r/8 ≤ (csp/8)*g.L := by
            rw [hgL]
            nlinarith only [K.r_le', hLc]
          refine (incoming_order_coarse hg (by positivity) hcsp.le hscale hX Z u h).trans ?_
          have hGexp : 0 ≤ Gexp := Real.exp_nonneg _
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hGexp) (Real.exp_nonneg _)
          split
          · exact hCfτ.trans (le_add_of_nonneg_right hA)
          · exact (hbound j (by omega) hjl).trans (le_add_of_nonneg_left zero_le_one))
    have h₁ := hfine' Dall hDall.le (fun j _ hj => sum_cap (hj.trans (hlk.trans hk₈)))
    exact ⟨h₁.1,h₁.2,fun hgt hlt =>
      (hfine' Dlo hDlo.le fun l' h₄ hl' => hlowM l' h₄ (by omega)).2⟩
  let l : degrees := ⟨k,hk,hk₈⟩
  have hqCa : Ca l ≤ Ca₀ := by
    simpa only [Ab, dite_eq_left (show 1 ≤ k ∧ k ≤ 8 from ⟨hk,hk₈⟩)]
      using sum_cap (A := Ab) hk₈
  have hh := hA l g D₁ hg V E hE hD₁
    (by simpa only [hD₁t] using hsupport) hV₂
    (by simpa only [hD₁t] using hcentre) hθ ht ht₁ hCschur.le
    ((withProfiles_outputRegular D trunc₀ radial₀ (hDt.symm ▸ penCut) wallCut θ).2 hreg)
    K' (by rwa [hD₁φ]) hγ hr hR.le hη hCref.le hbare hCq₀.le hAll.le hLow.le
    (by positivity : 0 ≤ leaf*D₁.tests.τ) hrr' hrη hηr₀ href
    (fun n hn => by rw [hgL]; exact hfields n hn) hW
    (fun n hn j hj hjk I v hv => hMoment n hn j hj hjk I v hv) hQb hbarejet I v hv
  rw [hgL, withProfiles_output] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (Real.exp_nonneg _))
  have hDk : (((d+1 : ℕ) : ℝ)^k) ≤ DD :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ d+1 by omega)) hk₈
  have hpos : 0 ≤ 2*Cref*(1+S) + bare + Cq₀ + D₁.tests.τ + H*(max 1 Low)^16 +
      H*(max 1 All)^15*(leaf*D₁.tests.τ) := by positivity
  have hbound := add_le_add (mul_le_mul_of_nonneg_right hDk hpos)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqCa hCschur.le) ht.le)
  refine hbound.trans ?_
  have hf := absorb_size_budget (D := DD) (C := Ca₀*Cschur) (Cref := 2*Cref*(1+S))
    (top := Ctop₀*M m*(L : ℝ)^(3-(m : ℤ))) (p := Cpure) (lo := Dlo) (cf := Cf)
    (Cq := Cq₀) (mid := H*(max 1 Low)^16) (high := H*(max 1 All)^15) (leaf := leaf)
    ht.le (Real.exp_nonneg (-(1 : ℝ)*D.b))
  dsimp only [bare, Clower, Cbullet]
  rw [hD₁t] at hf ⊢
  convert hf using 1
  ring

end SigmaModel.RegularSizeEstimate

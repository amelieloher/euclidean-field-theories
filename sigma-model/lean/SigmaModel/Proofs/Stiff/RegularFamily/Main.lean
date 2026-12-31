module

public import SigmaModel.Proofs.Stiff.RegularFamily.Family
public import SigmaModel.Proofs.Stiff.Convexity.Proof
public import SigmaModel.Proofs.Stiff.Taylor.Proof

/-! # RegularFamily (P2:L2465, P2:L2610, P2:L2643), using the local conditional convexity estimates. -/

public section

open Set SigmaModel.Compact SigmaModel.Stiff

namespace SigmaModel.RegularFamily

private theorem stepRegular_constant {g : Grid} {d : ℕ}
    {τ csp b M' p : ℝ} {M : ℕ → ℝ} {C : ℝ} {D : ConditionalData g d}
    (h : Pred.StepRegular τ csp b M M' p D.incoming.U D.incoming.K)
    (hM : ∀ k ≤ 8, M k ≤ C) :
    Pred.StepRegular τ csp b (fun _ => C) M' p D.incoming.U D.incoming.K := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun m hm hm₈ I v hv q hq => ?_⟩
  obtain ⟨hb, hcmp⟩ := h.2.2.2 m hm hm₈ I v hv q hq
  exact ⟨hb.trans (mul_le_mul_of_nonneg_right (hM _ (max_le (by norm_num) hm₈))
    (Real.exp_nonneg _)), hcmp⟩

private theorem small_from_majorant {τ H C x : ℝ}
    (hτ : 0 < τ) (hτ' : τ < 1) (hH : 0 ≤ H) (hC : 0 ≤ C) (hx : 0 ≤ x)
    (hbound : x ≤ H*τ) (hsmall : τ ≤ (1 + 4*C*(H + H^2))⁻¹) :
    C * (τ^2*x + x^2) ≤ 1/4 := by
  have hτ₂ : τ^2 ≤ τ := by nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr hτ'.le)]
  have hτ₃ : τ^3 ≤ τ := by nlinarith [mul_le_mul_of_nonneg_right hτ₂ hτ.le]
  have hpos : 0 < 1 + 4*C*(H + H^2) := by positivity
  have hquot : τ ≤ 1 / (1 + 4*C*(H + H^2)) := by rwa [one_div]
  have hprod := (le_div_iff₀ hpos).mp hquot
  have hx₂ : x^2 ≤ (H*τ)^2 := by gcongr
  have hx₃ := mul_le_mul_of_nonneg_left hbound (sq_nonneg τ)
  calc
    _ ≤ C * (τ^2*(H*τ) + (H*τ)^2) :=
      mul_le_mul_of_nonneg_left (add_le_add hx₃ hx₂) hC
    _ = C * (H*τ^3 + H^2*τ^2) := by ring
    _ ≤ C * (H*τ + H^2*τ) := by gcongr
    _ ≤ _ := by nlinarith

end SigmaModel.RegularFamily

namespace SigmaModel

open RegularFamily

/-- P2:L2465, P2:L2610, P2:L2643. The same convexity constant works throughout the
local chart, and both coordinate conventions give the same derivatives. -/
theorem RegularFamily.proof : RegularFamily.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨cstar, _, hcstar, _, hInv⟩ :=
    ConditionalConvexity.proof d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨_, _, hTaylor⟩ := ConditionalTaylor.proof d hd c B a hc hB ha trunc
  refine ⟨cstar, hcstar, fun csp hcsp => ?_⟩
  obtain ⟨Li, hLi, hi⟩ := hInv csp hcsp
  obtain ⟨Lt, hLt, ht⟩ := hTaylor csp hcsp
  refine ⟨max Li Lt, hLi.trans (le_max_left _ _), fun L hL hLc M hM M' p Cc ac hM' hp hCc hac => ?_⟩
  let MC := 1 + ∑ k ∈ Finset.range 9, M k
  have hMC : 0 < MC := by
    have h := Finset.sum_nonneg (s := Finset.range 9) fun k _ => (hM k).le
    dsimp [MC]
    linarith
  have hMle (k : ℕ) (hk : k ≤ 8) : M k ≤ MC := by
    have h := Finset.single_le_sum (s := Finset.range 9) (fun j _ => (hM j).le)
      (Finset.mem_range.mpr (show k < 9 by omega))
    dsimp [MC]
    linarith
  obtain ⟨τi, σi, _, _, hτi, hτi', hσi, hσi', _, _, hInv'⟩ :=
    hi L ((le_max_left _ _).trans hL) hLc MC M' p Cc ac hMC hM' hp hCc hac
  obtain ⟨_, τt, _, hτt, _, hTaylor'⟩ :=
    ht L ((le_max_right _ _).trans hL) hLc MC M' hMC hM'
  let A := 2*(4*CompactMargins.expMass ac)
  have hA : 0 ≤ A := by dsimp [A]; linarith [CompactMargins.expMass_pos hac]
  let cap := (1 + 4*Cc*(A + A^2))⁻¹
  have hcap : 0 < cap := by dsimp [cap]; positivity
  let τ₀ := min τi (min τt cap)
  have hτ₀ : 0 < τ₀ := lt_min hτi (lt_min hτt hcap)
  have hτ₀i : τ₀ ≤ τi := min_le_left _ _
  have hτ₀t : τ₀ ≤ τt := (min_le_right _ _).trans (min_le_left _ _)
  have hτ₀cap : τ₀ ≤ cap := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨τ₀, σi, hτ₀, hτ₀i.trans_lt hτi', hσi, hσi', fun tests hv hr pen wall j Ader Ch ch
    hCh hch => ?_⟩
  have hri : ConditionalRadii tests τi σi :=
    ⟨hr.1, hr.2.1.trans hτ₀i, hr.2.2⟩
  obtain ⟨b₀, hb₀, N₀, hN₀, hI'⟩ := hInv' tests hv hri pen wall j Ader Ch ch hCh hch
  refine ⟨b₀, hb₀, N₀, hN₀, fun g hg D hDφ hDt htr hra hpen hwall hb hD V hV E hE N hN => ?_⟩
  have hsv : D.tests.Valid := hDt ▸ hv
  have hτ : 0 < D.tests.τ := hDt ▸ hr.1
  have hτ' : D.tests.τ < 1 := hDt ▸ (hr.2.1.trans_lt (hτ₀i.trans_lt hτi'))
  have hτt' : D.tests.τ ≤ τt := hDt ▸ hr.2.1.trans hτ₀t
  have hτcap : D.tests.τ ≤ cap := hDt ▸ hr.2.1.trans hτ₀cap
  have hbpos : 0 < D.b := zero_lt_one.trans_le (hb₀.trans hb)
  obtain ⟨hgD, hφD, htestD, hprec, hquad, hreg, hbτ, hcentres, hhist⟩ := hD
  have hreg' := stepRegular_constant hreg hMle
  have hD' : D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => MC) Ader j :=
    ⟨hgD, hφD, htestD, hprec, hquad, hreg', hbτ, hcentres, hhist⟩
  have ih := hI' g hg D hDφ hDt htr hra hwall hpen hb hD'
  have th := hTaylor' g hg hgD D hφD htr hτ hτt' hbτ hprec hquad p hreg'
  have hchart (u : Config g.Y (d+1)) (hu : u ∈ chart (2*D.tests.τ)) :
      u ∈ chart (2*tests.τ) := hDt ▸ hu
  have hV' : V ∈ chart (2*D.tests.τ) := hDt.symm ▸ hV
  have hpred (x : g.X) : g.predict D.φ D.incoming.K V x ≠ 0 := by
    have hx := (ih V hV).1 x
    rw [hDφ]
    exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 3/4).trans hx)
  obtain ⟨S⟩ := local_chart D hV' hpred hE
  have hdom : S.FineDomain E := by
    unfold LocalChart.FineDomain
    intro t ht z
    have hh := th (read V t) (S.read_chart ht) _ (S.frame hE ht)
    let q : Config g.X (d+1) := fun x => ⟨_, by
      rw [Metric.mem_sphere, dist_zero_right, hh.1 z x]⟩
    obtain ⟨hchart, hmean⟩ := hh.2.1 z q (fun _ => rfl)
    exact ⟨q, fun _ => rfl, hchart, fun Y =>
      norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 3/4).trans (hmean Y))⟩
  obtain ⟨Sstar, hcentre⟩ := hcentres
  have hcS : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension (fun u => (D.centres u x : Amb (d+1))))
      (ambientChart (chart (4 * D.tests.τ))) := hcentre.2.1.2.2
  have hsmall (t : g.Y × Fin (d+1) → ℝ) (ht : t ∈ S.U) (x : g.X) :
      ‖LocalChart.centre (D := D) (V := V) E x t‖ ≤ 1/4 := by
    apply S.centre_small hE ht x
    have hu := S.read_chart ht
    have hu' : read V t ∈ chart (4*D.tests.τ) := fun e => (hu e).trans (by linarith)
    have h1 := (hcentre.2.2.2.2 (read V t) hu' x).2.2
    have h2 : g.majorant ac (read V t) x ≤ A*D.tests.τ :=
      (ConditionalInterpolation.majorant_le hac hτ.le hu x).trans_eq (by dsimp [A]; ring)
    have h3 : 0 ≤ g.majorant ac (read V t) x :=
      Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    exact h1.trans (small_from_majorant hτ hτ' hA hCc.le h3 h2 hτcap)
  have H : FamilyInput S E :=
    ⟨hE, by omega, hτ, hτ', hdom, hreg.1, hhist.2.1, hhist.2.2.1, hprec.1,
      S.centre_smooth hE hτ hcS, hsmall, hsv⟩
  have hpot (t : g.Y × Fin (d+1) → ℝ) (ht : t ∈ S.U) :
      EuclidPotential (D.ambientFamily V E N t) (cstar/(L : ℝ)^2) := by
    obtain ⟨_, _, hf⟩ := ih (read V t) (hchart _ (S.read_chart ht))
    obtain ⟨_, _, _, _, hpot⟩ := hf _ (S.frame hE ht)
    rw [funext (S.ambientFamily_apply N ht)]
    exact (hpot N hN).1
  have hfam := family_on_chart H N (fun m hm => hN₀.trans (hN m hm)) hpot
  exact ⟨⟨S.U, S.base_mem, hfam⟩,
    mixed_identity D V E N S.isOpen S.base_mem hfam.1.2.1,
    free_energy_identity D V E N hbpos S.base_mem hfam⟩

end SigmaModel



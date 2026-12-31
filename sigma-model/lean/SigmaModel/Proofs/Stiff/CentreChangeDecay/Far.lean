module

public import SigmaModel.Proofs.Stiff.CentreChangeDecay.Terms
public import SigmaModel.Proofs.Stiff.CentreChangeDecay.Inputs
public import SigmaModel.Proofs.Stiff.DiskExtension.Majorant
public import SigmaModel.Proofs.Compact.PassExtension.Geometry

/-!
# The two endpoints near a site far from the changed blocks (P2:L2842–2846)

Helpers for `CentreChangeDecay.Stmt`: the data of one endpoint, and the difference of the two
site derivatives at a site whose distance to the blocks near `A` is positive.
-/

public section

namespace SigmaModel.CentreChangeDecay

open Compact CentreDiskExtension Stiff Finset

variable {g : Grid} {d : ℕ}

/-- The energy data of one coarse field, in the frame at its centres. -/
structure AtCentres (D : ConditionalData g d) (V : Config g.Y (d+1))
    (fr : Amb (d+1) → Amb d → Amb (d+1)) (Dat : Data g (d+1) d)
    (C Km K0 R1 : ℝ) (Γ ξ : g.X → g.X → ℝ) : Prop where
  S_eq : ∀ x, Dat.T.S x = (D.centres V x : Amb (d+1))
  e_eq : ∀ x a, Dat.T.e x a = fr (D.centres V x) a
  φ_eq : Dat.φ = D.φ
  K_eq : Dat.K = D.incoming.K
  V_eq : Dat.V = fun Y => (V Y : Amb (d+1))
  rem_eq : Dat.rem = normalizedExtension (remainder D.incoming.K D.incoming.U)
  lz_eq : Dat.lz = historyLog D V
  b_eq : Dat.b = D.b
  bounds : Dat.Bounds D.tests.τ C Km K0 R1 1 Γ ξ

/-- A block near `A` in the square of radius `j` puts the centre block near `A`. -/
private theorem ball_agree {A : Finset g.Y} {j : ℕ} {Z : g.Y}
    (hZ : Z ∉ neighbourhood A (2 * j + 1)) : ∀ Y ∈ ball Z j, Y ∉ A := by
  intro Y hY hA
  refine hZ (mem_filter.2 ⟨mem_univ _, Y, hA, ?_⟩)
  have h := (CompactPass.mem_ball_iff Z Y j).1 hY
  have h1 := (le_max_left _ _).trans h
  have h2 := (le_max_right _ _).trans h
  unfold siteDist
  omega

/-- A block within `k` blocks of a site which is `(L+1)(k+4)` closer than all sites of the
blocks near `A` is not one of them. -/
private theorem block_far (hg : g.Legal) {N : Finset g.Y} (x : g.X) {l k : ℕ}
    (hl : ∀ u : g.X, g.index u ∈ N → l ≤ siteDist x u) (hk : (g.L + 1) * (k + 4) < l)
    {Z : g.Y} (hZ : siteDist Z (g.index x) ≤ k) (hne : ∃ u : g.X, g.index u = Z) : Z ∉ N := by
  intro hN
  obtain ⟨u, hu⟩ := hne
  have h1 := CompactMinimumComparison.fine_dist_le g hg x u
  rw [hu, siteDist_symm_eq (g.index x)] at h1
  have h2 := hl u (hu ▸ hN)
  have h3 : (g.L + 1) * (siteDist Z (g.index x) + 4) ≤ (g.L + 1) * (k + 4) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- The difference of the two site derivatives away from the changed blocks: the far kinetic
entries, the agreement of the remainder and the agreement of the history. -/
theorem abs_endpoint_sub_le {D : ConditionalData g d} {V : Bool → Config g.Y (d+1)}
    {fr : Amb (d+1) → Amb d → Amb (d+1)} {Dat : Bool → Data g (d+1) d} {C Km K0 R1 : ℝ}
    {Γ ξ : g.X → g.X → ℝ} (X : ∀ t, AtCentres D (V t) fr (Dat t) C Km K0 R1 Γ ξ)
    (hg : g.Legal) {csp M' p B S Ch ch vh : ℝ} {M : ℕ → ℝ} {j : ℕ}
    (hstep : Pred.StepRegular D.tests.τ csp D.b M M' p D.incoming.U D.incoming.K)
    (hhist : D.HistoryControl Ch ch vh) (hvh : 0 ≤ vh)
    (hsmall : Ch * Real.exp (-ch * D.b) ≤ 1) (hb : 1 ≤ D.b)
    (hloc : g.LocalCentres D.tests.τ j D.centres) (hB : 0 ≤ B) (hcsp : 0 ≤ csp)
    (hKdec : ∀ x y, |D.incoming.K x y| ≤ B * Real.exp (-2 * csp * siteDist x y))
    (hS : ∀ x : g.X, ∑ y, Real.exp (-csp * siteDist x y) ≤ S)
    (hV4 : ∀ t, V t ∈ chart (4 * D.tests.τ)) {A : Finset g.Y}
    (hagree : ∀ Y ∉ A, V false Y = V true Y) {u : g.X → Amb d}
    (hu : u ∈ Data.box (g := g) (d := d) D.tests.τ) (x : g.X) (l : ℕ) (hl1 : 1 ≤ l)
    (hl : ∀ v : g.X, g.index v ∈ neighbourhood A (2 * j + 1) → l ≤ siteDist x v)
    {a : Amb d} (ha : ‖a‖ ≤ 1) :
    |fderiv ℝ (energy (Dat true)) ((Dat true).T.spin u)
        (Pi.single x ((Dat true).T.lin u x a)) -
      fderiv ℝ (energy (Dat false)) ((Dat false).T.spin u)
        (Pi.single x ((Dat false).T.lin u x a))| ≤
      4 * B * S * Real.exp (-csp * l) + 2 * (M' * Real.exp csp * Real.exp (-csp * l)) +
        4 * Real.exp (5 * vh) * Real.exp (-vh * ((l : ℝ) / (g.L + 1))) := by
  have hnotin (y : g.X) (hy : siteDist x y < l) : g.index y ∉ neighbourhood A (2 * j + 1) :=
    fun h => absurd (hl y h) (not_le.mpr hy)
  have hidx : g.index x ∉ neighbourhood A (2 * j + 1) :=
    hnotin x (by rwa [siteDist_self_eq])
  have hcen (y : g.X) (hy : g.index y ∉ neighbourhood A (2 * j + 1)) :
      D.centres (V true) y = D.centres (V false) y :=
    hloc.2.1 (V true) (V false) y fun Y hY => (hagree Y (ball_agree hy Y hY)).symm
  have hTS (y : g.X) (hy : g.index y ∉ neighbourhood A (2 * j + 1)) :
      (Dat true).T.S y = (Dat false).T.S y := by
    rw [(X true).S_eq, (X false).S_eq, hcen y hy]
  have hTe (y : g.X) (hy : g.index y ∉ neighbourhood A (2 * j + 1)) :
      (Dat true).T.e y = (Dat false).T.e y := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [(X true).e_eq, (X false).e_eq, hcen y hy]
  have hspin (y : g.X) (hy : g.index y ∉ neighbourhood A (2 * j + 1)) :
      (Dat true).T.spin u y = (Dat false).T.spin u y := by
    rw [CentreFrame.spin, CentreFrame.spin, hTS y hy, hTe y hy]
  have hlin : (Dat false).T.lin u x a = (Dat true).T.lin u x a := by
    rw [CentreFrame.lin, CentreFrame.lin, hTS x hidx, hTe x hidx]
  rw [hlin]
  obtain ⟨w, hwdef⟩ : ∃ w, w = (Dat true).T.lin u x a := ⟨_, rfl⟩
  have hw : ‖w‖ ≤ 2 :=
    hwdef ▸ (Dat true).T.norm_lin_le (Data.le_half_of_box (X true).bounds hu x) ha
  rw [← hwdef]
  choose q hq hqe using fun t => Data.exists_config (X t).bounds hu
  have hqq (y : g.X) (hy : g.index y ∉ neighbourhood A (2 * j + 1)) : q true y = q false y := by
    refine Subtype.ext ?_
    have h1 := congrFun (hqe true) y
    have h2 := congrFun (hqe false) y
    rw [h1, h2, hspin y hy]
  have hVA (Y : g.Y) (hY : Y ∉ neighbourhood A (2 * j + 1)) : V true Y = V false Y :=
    (hagree Y fun hA => hY (mem_filter.2 ⟨mem_univ _, Y, hA, by
      rw [siteDist_self_eq]
      exact Nat.zero_le _⟩)).symm
  have hne (Z : g.Y) : ∃ v : g.X, g.index v = Z := by
    by_contra h
    have h1 := (X true).bounds.Q_sum Z
    rw [sum_eq_zero fun v _ => Q_eq_zero g _ fun hv => h ⟨v, hv⟩] at h1
    exact zero_ne_one h1
  have hRem : |fderiv ℝ (Dat true).rem ((Dat true).T.spin u) (Pi.single x w) -
      fderiv ℝ (Dat true).rem ((Dat false).T.spin u) (Pi.single x w)| ≤
        2 * (M' * Real.exp csp * Real.exp (-csp * l)) := by
    rw [(X true).rem_eq, ← hqe true, ← hqe false]
    exact abs_fderiv_remainder_sub_le hstep (hq true) (hq false) x hw l hl1
      fun y hy => hqq y (hnotin y (by rwa [siteDist_symm_eq]))
  have hHist : |fderiv ℝ (Dat true).lz ((Dat true).T.spin u) (Pi.single x w) -
      fderiv ℝ (Dat false).lz ((Dat false).T.spin u) (Pi.single x w)| ≤
        4 * Real.exp (5 * vh) * Real.exp (-vh * ((l : ℝ) / (g.L + 1))) := by
    rw [(X true).lz_eq, (X false).lz_eq, ← hqe true, ← hqe false]
    refine abs_fderiv_historyLog_sub_le D hhist hvh hsmall (hV4 true) (hV4 false) (hq true)
      (hq false) x hw l fun k hk => ⟨fun Y hY => ?_, fun y hy => ?_⟩
    · exact hVA Y (block_far hg x hl hk hY (hne Y))
    · exact hqq y (block_far hg x hl hk hy ⟨y, rfl⟩)
  exact abs_fderiv_energy_sub_le (X true).bounds (X false).bounds
    (by rw [(X true).K_eq, (X false).K_eq]) (by rw [(X true).rem_eq, (X false).rem_eq])
    (by rw [(X true).φ_eq, (X false).φ_eq]) (by rw [(X true).b_eq, (X false).b_eq])
    ((X true).b_eq ▸ hb) hu hu x hw hB hcsp (fun y => by rw [(X true).K_eq]; exact hKdec x y)
    (hS x) l (fun y hy => hspin y (hnotin y hy)) (fun y hy => hspin y (hy ▸ hidx))
    (by rw [(X true).V_eq, (X false).V_eq]; exact congrArg _ (hVA _ hidx).symm) hRem hHist

end SigmaModel.CentreChangeDecay

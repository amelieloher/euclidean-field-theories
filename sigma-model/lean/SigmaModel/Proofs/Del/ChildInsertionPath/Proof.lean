module

public import SigmaModel.Statements.Del.InsertionPath
public import SigmaModel.Proofs.Del.ChildInsertionPath.Path
public import SigmaModel.Proofs.Stiff.LocalMinimum.Remainder

/-!
# DelChildInsertionPath, P2:L4012–4049

The path joining the coarse insertion to the insertion at a child face, from the energy of one
exact insertion (`DelCompactProfileEnergy`) and the bounds of the chain.

The proof differs from the paper's in one step: the kernel force bound of P2:L4026–4045 is not
used, since on the last segment the convexity of the quadratic part and the pointwise bound
`O(1/s)` on the kernel applied to the field suffice.
-/

public section

namespace SigmaModel

open Compact Stiff Del Filter

namespace DelChildInsertionPath

/-- A chain of valid rules supplies the facts on one observation. -/
private theorem data_of_chain {L : ℕ} {r : Rules 3 L} (hr : r.Valid) {ψ : ℝ → ℝ}
    {frame : Sph 3 → Sph 3} {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}
    {D : Chain (r.schedule H β R) hs} (hD : r.ChainValid D) (i : Fin (r.schedule H β R).J)
    {Sstar : Config ((r.schedule H β R).grid hs false i).Y 3 →
      Config ((r.schedule H β R).grid hs false i).X 3}
    (hmin : ((r.schedule H β R).grid hs false i).MinimumFamily r.φ (D.b i.val) r.t.τ
      (D.incoming false i) Sstar)
    {c : Consts} {s : ℝ} (e1 : c.L = L) (e2 : c.S = r.B * expMass r.csp) (e3 : c.B = r.B)
    (e4 : c.csp = r.csp) (e5 : c.M4 = r.M 4) (e6 : c.Cq = r.Cquad) (e7 : c.ac = r.ac)
    (e8 : c.a = r.aPred) (e9 : c.Bp = r.B) (e10 : c.Cpred = r.Cpred) (e11 : c.η = r.η)
    (e12 : c.s₀ = r.s₀) (e13 : c.tests = r.t)
    (size : 100000 * (c.L * c.D * s + c.s₀ + 1) <
      ((r.schedule H β R).grid hs false i).coarse)
    (force : ∀ q ∈ chart (R := ((r.schedule H β R).grid hs false i).fine) (n := 3) r.t.τ,
      ∀ o, ∀ v : Amb 3, ‖v‖ ≤ 1 →
        |jet (remainder (D.incoming false i).K (D.incoming false i).U) q ![o] ![v]| ≤ c.Cf *
          (∑ x, Real.exp (-(r.csp / 8) * siteDist o x) * ‖(q x : Amb 3) - q o‖) ^ 3)
    (energy : ∀ t : ℝ, s ≤ t → t ≤ c.L * s →
      ∀ (p : ((r.schedule H β R).grid hs false i).X) (offset : E2), ‖offset‖ ≤ 1 →
      ∀ (b : Sph 3) (phase : Sph 2) (sign : Fin 2),
      |spinEnergy c.tests (D.incoming false i).U
          (exactInsert ψ (c.D * t) t frame p offset b phase sign (fun _ => b)) -
        spinEnergy c.tests (D.incoming false i).U (fun _ => b) - 4 * Real.pi| ≤ c.eps / 4) :
    Data c s ((r.schedule H β R).grid hs false i) r.φ ψ frame (D.incoming false i).U
      (D.incoming false i).K Sstar := by
  have hr' := hr
  obtain ⟨-, -, -, -, ht, -, -, hcsp, -, -, -, -, -, hM, -, -, -, -, -, -, hcQ, hB, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, hτz, hτzτ, hTτ, -⟩ := hr'
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  have hT : 0 < r.t.T := ht.2.2.2.2.2.2.2.1
  have hlevel := (hD.2.1 i.castSucc).1 false
  have hobs := hD.2.2.1 false i
  have hstep := hD.2.2.2.2.2.2.1 i
  obtain ⟨hlegal, hquad, -, -, -, hpred, hsum, -⟩ := hobs
  obtain ⟨hsm, -, -, hjet⟩ := hlevel.1
  obtain ⟨-, -, -, -, hpredict, hS⟩ := hstep
  obtain ⟨-, hnear, hlocal⟩ := hS Sstar hmin
  have chordBound {N : ℕ} [NeZero N] (q : Config (Site N N) 3)
      (hq : Ecut r.t.rate q < 3 * r.t.T) (e : Bond N) : chord q e ≤ r.t.τ / 8 :=
    (chord_le_of_Ecut hq hT hτz.le hTτ e).trans hτzτ.le
  refine
    { legal := hlegal
      side := e1.symm
      size := size
      kern := ?_
      decay := ?_
      smooth := ?_
      crude := ?_
      force := ?_
      incr := ?_
      weight := ?_
      sum_one := hsum
      predict := ?_
      near := ?_
      local_min := ?_
      chordX := ?_
      chordV := ?_
      energy := energy }
  · obtain ⟨hsymm, hrow, hpsd, hdecay⟩ := hquad
    refine ⟨hsymm, hrow, fun f => le_trans ?_ (hpsd f), fun x => ?_⟩
    · have : 0 ≤ dirichlet f := Finset.sum_nonneg fun _ _ => sq_nonneg _
      positivity
    · rw [e2]
      refine (Finset.sum_le_sum fun y _ => ?_).trans
        ((Finset.mul_sum _ _ _).symm.le.trans
          (mul_le_mul_of_nonneg_left (sum_exp_le hcsp x) hB.le))
      refine (hdecay x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le)
      have := mul_nonneg hcsp.le (Nat.cast_nonneg (α := ℝ) (siteDist x y))
      linarith
  · rw [e3, e4]
    exact hquad.2.2.2
  · rw [e13]
    intro q hq
    exact (CompactMinimumComparison.remainder_smooth (D.incoming false i).U
      (D.incoming false i).K hsm q hq).differentiableAt (by simp)
  · rw [e13, e5]
    intro q hq x v hv
    have h := (hjet 1 le_rfl (by norm_num) ![x] ![v] (fun j => by
      fin_cases j
      exact hv) q hq).1
    refine h.trans (mul_le_of_le_one_right (hM _).le (Real.exp_le_one_iff.mpr ?_))
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hcsp.le (Nat.cast_nonneg _))
  · rw [e13, e4]
    exact force
  · rw [e13, e11, e12]
    exact hlevel.2
  · intro x Y
    rw [e9, e8]
    refine le_trans (le_add_of_nonneg_right ?_) (hpred x Y 0)
    exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  · rw [e10, e1]
    exact hpredict
  · rw [e13, e6]
    exact hnear
  · rw [e13, e6, e7]
    exact hlocal
  · rw [e13]
    exact chordBound
  · rw [e13]
    exact chordBound

/-- The fine sites of a test square about a child face lie in the large square. -/
private theorem child_near {c : Consts} {s : ℝ} (hc : c.Good) (hL : Large c s) {g : Grid}
    (hg : g.Legal) (side : g.L = c.L) {p : g.Y} {p' x : g.X} (hp' : p' ∈ g.block p)
    (hx : x ∈ testSquare c.D s p') : Near (refineCorner g p) (radB c s) x := by
  have h1 : Near (refineCorner g p) c.L p' := by
    rw [← side]
    exact near_of_mem_block hg p hp'
  have h2 : Near p' (Nat.ceil (20 * c.D * s) + 1) x := by
    simp only [testSquare, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine near_of_faceOffset_coord hx ?_
    push_cast
    linarith
  refine near_mono (near_trans h1 h2) ?_
  have hd := d_large hc hL
  have h3 := Ld_large hc hL
  have h4 := (side_facts hc hL).2
  have h5 := (radB_bounds hc hL).1
  have h6 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 20 * c.D * s by linarith)
  have key : ((c.L + (Nat.ceil (20 * c.D * s) + 1) : ℕ) : ℝ) ≤ radB c s := by
    push_cast
    linarith
  exact_mod_cast key

/-- One face of the children, at large scale. -/
private theorem face_paths {c : Consts} {s : ℝ} (hc : c.Good) (hL : Large c s) {g : Grid}
    {φ ψ : ℝ → ℝ} {frame : Sph 3 → Sph 3} {U : Config g.X 3 → ℝ} {K : Matrix g.X g.X ℝ}
    {Sstar : Config g.Y 3 → Config g.X 3} {p : g.Y} {V V' : Config g.Y 3} {coarsePhase : Sph 2}
    {sign : Fin 2} {X X' : Config g.X 3} (hd : Data c s g φ ψ frame U K Sstar)
    (hF : Faces c s g ψ frame Sstar p V V' coarsePhase sign X X') (hf : Del.IsFrame frame)
    (hψ : ProfileFacts ψ c.D c.A) (p' : g.X) (hp' : p' ∈ g.block p) :
    X ∈ insertionEvent c.D s p' ∧ ∀ finePhase : Sph 2,
      Del.BallPath c.tests (Compact.ball (refineCorner g p) (Nat.ceil (6 * c.L * c.D * s) + 2))
        ∅ U ψ c.D s frame c.eps (min (c.tests.τ / 8) (c.tests.ε / 4)) (3 * c.arc) 3
        (insertionMap ψ (c.D * s) s frame p' (baseSite c.D s p') finePhase sign X) X' := by
  refine ⟨fun e h1 h2 => ?_, fun finePhase => ?_⟩
  · have hs := scale_pos hc hL
    rw [Real.rpow_neg hs.le, Real.rpow_ofNat]
    exact X_chord hc hL hd hF e (child_near hc hL hd.legal hd.side hp' h1)
      (child_near hc hL hd.legal hd.side hp' h2)
  · obtain ⟨Z, hZ⟩ := exists_family hc hL hd hF hf hψ p' hp' finePhase
    exact ballPath hc hL hZ hd hF.cutX

/-- The energy of an exact insertion on a constant field, at all the scales of one step. -/
private theorem energy_bound {C C_D ratio eps s t b : ℝ} (heps : 0 < eps) (hratio : 1 ≤ ratio)
    (hCD : 0 < C_D) (hC8 : 8 * C / eps ≤ ratio) (hs : 16 * C_D / eps ≤ s)
    (hst : s ≤ t) (hb : 16 * C_D / eps ≤ b) :
    C / ratio ^ 2 + C_D / t + C_D / b ≤ eps / 4 := by
  have h0 : 0 < 16 * C_D / eps := by positivity
  have key (u : ℝ) (hu : 16 * C_D / eps ≤ u) : C_D / u ≤ eps / 16 := by
    have hu0 : 0 < u := h0.trans_le hu
    rw [div_le_iff₀ heps] at hu
    rw [div_le_iff₀ hu0]
    linarith
  have h1 := key t (hs.trans hst)
  have h2 := key b hb
  have h3 : C / ratio ^ 2 ≤ eps / 8 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ heps] at hC8
    have h4 : ratio ≤ ratio ^ 2 := le_self_pow₀ hratio two_ne_zero
    have h5 := mul_le_mul_of_nonneg_left h4 heps.le
    linarith
  linarith

end DelChildInsertionPath

open DelChildInsertionPath

theorem DelChildInsertionPath.proof_of (h : DelCompactProfileEnergy.Stmt) :
    DelChildInsertionPath.Stmt := by
  intro L r hr ψ hψ frame hf eps heps _
  have hr' := hr
  obtain ⟨-, hL10, -, -, ht, -, -, hcsp, hη, -, -, -, -, hM, -, -, -, -, -, -, -, hB, haP, -, hac,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCq, -, -, -, hCpred, -⟩ := hr'
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  have hT : 0 < r.t.T := ht.2.2.2.2.2.2.2.1
  have hε : 0 < r.t.ε := ht.2.2.2.2.2.2.2.2.2.2.2.1
  have hδ : 0 < r.t.δ := ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨C, hC, hprof⟩ := h L r hr ψ hψ frame hf
  set Mstar : ℝ := (∑ k ∈ Finset.range 9, |r.M k|) + 1 with hMstar
  have hMs : 0 < Mstar := by
    have : 0 ≤ ∑ k ∈ Finset.range 9, |r.M k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  obtain ⟨Cf, hCf, hforce⟩ :=
    ConditionalLocalMinimum.step_remainder_force (n := 3) le_rfl (r := r.csp) (M := Mstar)
      (M' := r.M') hcsp hMs
  refine ⟨max 1 (8 * C / eps), le_max_left _ _, fun ratio hratio => ?_⟩
  have hratio1 : 1 ≤ ratio := (le_max_left _ _).trans hratio
  have hC8 : 8 * C / eps ≤ ratio := (le_max_right _ _).trans hratio
  obtain ⟨C_D, smin₁, H₀₁, hCD, -, -, hE⟩ := hprof ratio hratio1
  obtain ⟨A, hA, hunit, hpole, hlip⟩ := unitProfile_props ψ hψ ratio hratio1
  have facts : ProfileFacts ψ ratio A := ⟨hunit, hpole, hlip⟩
  set c : Consts :=
    { L := L, D := ratio, A := A, S := r.B * expMass r.csp, B := r.B, csp := r.csp, M4 := r.M 4,
      Cf := Cf, Cq := r.Cquad, ac := r.ac, a := r.aPred, Bp := r.B, Cpred := r.Cpred, η := r.η,
      s₀ := r.s₀, tests := r.t, eps := eps } with hcdef
  have hc : c.Good :=
    { L := hL10
      D := hratio1
      A := hA
      S := mul_nonneg hB.le (expMass_nonneg _)
      B := hB
      csp := hcsp
      M4 := (hM 4).le
      Cf := hCf.le
      Cq := zero_le_one.trans hCq
      ac := hac
      a := haP
      Bp := hB
      Cpred := by
        refine hCpred.trans_le (div_le_div_of_nonneg_right ?_ (by norm_num))
        refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by norm_num)
        exact_mod_cast (by omega : 1 ≤ L)
      η := hη
      τ := hτ
      chordε := hε
      δ := hδ
      T := hT
      eps := heps }
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((large_eventually c hc).and
    ((eventually_ge_atTop smin₁).and (eventually_ge_atTop (16 * C_D / eps))))
  refine ⟨max a 1, le_max_right _ _, fun scale hscale => ?_⟩
  obtain ⟨hL, hs1, hsD⟩ := ha scale ((le_max_left _ _).trans hscale)
  have harc : 0 ≤ c.arc := by
    have h1 : 0 ≤ c.D := zero_le_one.trans hc.D
    have h2 := hc.A.le
    unfold Consts.arc Consts.speed
    positivity
  refine ⟨max (max (scale ^ 2) H₀₁) (16 * C_D / eps), 3 * c.arc,
    min (r.t.τ / 8) (r.t.ε / 4), 3, (le_max_left _ _).trans (le_max_left _ _),
    mul_nonneg (by norm_num) harc, lt_min (by positivity) (by positivity), ?_⟩
  intro H β R hH hs D hD i g hsize Sstar hmin p V coarsePhase sign hV hVcut V' hV'cut X X' hX hX'
    hagree hwindow p' hp'
  have hbound : 16 * C_D / eps ≤ D.b i.castSucc.val :=
    ((le_max_right _ _).trans hH).trans (hD.2.2.2.1.2.2.1 i.val i.isLt.le)
  have hlegal : g.Legal := (hD.2.2.1 false i).1
  have hcoarse : (g.coarse : ℝ) ≤ g.fine := by
    have h1 := hlegal.2.2.1
    have h2 := Nat.mul_le_mul_right g.coarse hlegal.2.1
    exact_mod_cast (show g.coarse ≤ g.fine by omega)
  have size : 100000 * (c.L * c.D * scale + c.s₀ + 1) < g.coarse := hsize
  have energy (t : ℝ) (hst : scale ≤ t) (htL : t ≤ c.L * scale) (q : g.X) (offset : E2)
      (hoff : ‖offset‖ ≤ 1) (b : Sph 3) (phase : Sph 2) (sgn : Fin 2) :
      |spinEnergy c.tests (D.incoming false i).U
          (exactInsert ψ (c.D * t) t frame q offset b phase sgn (fun _ => b)) -
        spinEnergy c.tests (D.incoming false i).U (fun _ => b) - 4 * Real.pi| ≤ c.eps / 4 := by
    have hsize' : 100000 * (ratio * t + r.s₀ + 1) < (g.fine : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left htL (zero_le_one.trans hratio1)
      change 100000 * (c.L * ratio * scale + r.s₀ + 1) < (g.coarse : ℝ) at size
      have h2 : ratio * (c.L * scale) = c.L * ratio * scale := by ring
      linarith
    have const_chord (e : Bond g.fine) : chord (fun _ : g.X => b) e = 0 := by
      unfold chord
      rw [sub_self, norm_zero]
    have hchart : (fun _ : g.X => b) ∈ Compact.chart r.t.τ := fun e => by
      rw [const_chord]
      exact hτ
    have hcut : Ecut r.t.rate (fun _ : g.X => b) < 3 * r.t.T := by
      have h0 (x : g.X) : weightedEnergy r.t.rate (fun _ : g.X => b) x = 0 := by
        refine Finset.sum_eq_zero fun e _ => ?_
        rw [const_chord, Real.zero_rpow (by unfold Compact.p; norm_num), mul_zero]
      unfold Ecut
      simp only [h0, ciSup_const]
      positivity
    have key := hE H β R (((le_max_right _ _).trans (le_max_left _ _)).trans hH) hs D hD
      i.castSucc t (hs1.trans hst) hsize' q offset hoff (fun _ => b) b hchart hcut
      (fun _ _ => rfl) phase sgn
    exact key.trans (energy_bound heps hratio1 hCD hC8 hsD hst hbound)
  have force : ∀ q ∈ Compact.chart (R := g.fine) (n := 3) r.t.τ, ∀ o, ∀ v : Amb 3, ‖v‖ ≤ 1 →
      |jet (remainder (D.incoming false i).K (D.incoming false i).U) q ![o] ![v]| ≤ c.Cf *
        (∑ x, Real.exp (-(r.csp / 8) * siteDist o x) * ‖(q x : Amb 3) - q o‖) ^ 3 := by
    obtain ⟨h1, h2, h3, h4⟩ := ((hD.2.1 i.castSucc).1 false).1
    refine hforce g.fine r.t.τ (D.b i.val) r.power _ _ hτ ⟨h1, h2, h3, fun m hm hm' I v hv q hq =>
      ⟨(h4 m hm hm' I v hv q hq).1.trans
        (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)), (h4 m hm hm' I v hv q hq).2⟩⟩
    have hk : max 4 m ∈ Finset.range 9 := Finset.mem_range.mpr (by omega)
    have h5 := Finset.single_le_sum (s := Finset.range 9) (f := fun k => |r.M k|)
      (fun _ _ => abs_nonneg _) hk
    have h6 := le_abs_self (r.M (max 4 m))
    linarith
  have hd := data_of_chain hr (ψ := ψ) (frame := frame) hD i hmin (c := c) (s := scale)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl size force energy
  have hF : Faces c scale g ψ frame Sstar p V V' coarsePhase sign X X' :=
    ⟨hV, rfl, hVcut, hV'cut, hX, hX', hagree, hwindow⟩
  exact face_paths hc hL hd hF hf facts p' hp'

end SigmaModel

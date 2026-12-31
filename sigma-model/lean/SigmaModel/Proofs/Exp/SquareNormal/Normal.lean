module

public import SigmaModel.Proofs.Exp.SquareNormal.LocalNormal
public import SigmaModel.Statements.Exp.Scales
import SigmaModel.Proofs.Lift.FlatScore.BlockMean

/-!
# SquareErrorNormal (L1342–L1345, L1363–L1374)

Control the normal spin, mean and tangent-coordinate jets by the same quadratic
envelope. Every retained physical and affine row reads only these local spins.
-/

public section

namespace SigmaModel
namespace SquareNormal

open scoped Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n G G')

private theorem normal_affine_row {s : StepState n G G'} {o : G'} {h : RowOf G ⊕ G'}
    {B E : ℝ} (hE : 0 ≤ E)
    (hphys : JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n)
      (X.phys s.B (X.parent V) V h)) s.V (2 * (1 + B) ^ 2 * E))
    (hk : ∀ S : Finset G, ∑ x ∈ S, |X.rowK h x| ≤ 2 * (1 + B))
    (hfree : ∀ x ∈ X.free s.B s.m, X.rowK h x ≠ 0 →
      JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n) (X.coord V s.q x)) s.V E)
    (hfixed : ∀ x ∈ X.fixed s.B s.m, X.rowK h x ≠ 0 →
      JetAt 8 X.u' (fun V => X.cutA (X.turnSq V s.q x) *
        inner ℝ (s.V o : Amb n) (X.coord V s.q x)) s.V E) :
    JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n)
      (X.affineAt {s with V := V} (X.coord V s.q) h)) s.V
      ((2 * (1 + B) ^ 2 + 4 * (1 + B)) * E) := by
  have hf := jet_weighted_sum (X.free s.B s.m) (X.rowK h)
    (fun x V => inner ℝ (s.V o : Amb n) (X.coord V s.q x))
    hE (hk _) hfree
  have hg := jet_weighted_sum (X.fixed s.B s.m) (X.rowK h)
    (fun x V => X.cutA (X.turnSq V s.q x) * inner ℝ (s.V o : Amb n) (X.coord V s.q x))
    hE (hk _) hfixed
  have hh := jet_add hf (jet_add hphys hg)
  have he : 2 * (1 + B) * E + (2 * (1 + B) ^ 2 * E + 2 * (1 + B) * E) =
      (2 * (1 + B) ^ 2 + 4 * (1 + B)) * E := by ring
  rw [← he]
  simpa only [StepOn.affineAt, StepOn.affine, inner_add_right, inner_sum,
    inner_smul_right, smul_eq_mul, mul_assoc] using hh

private theorem normal_pair {s : StepState n G G'} {o : G'} {h : RowOf G ⊕ G'}
    {B E : ℝ} (hR : JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n)
      (X.phys s.B s.q V h)) s.V (2 * (1 + B) ^ 2 * E))
    (hD : JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n)
      (X.affineAt {s with V := V} (X.coord V s.q) h)) s.V
      ((2 * (1 + B) ^ 2 + 4 * (1 + B)) * E)) :
    JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n) (X.phys s.B s.q V h -
      X.affineAt {s with V := V} (X.coord V s.q) h)) s.V
      ((4 * (1 + B) ^ 2 + 4 * (1 + B)) * E) ∧
    JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n) (X.phys s.B s.q V h +
      X.affineAt {s with V := V} (X.coord V s.q) h)) s.V
      ((4 * (1 + B) ^ 2 + 4 * (1 + B)) * E) := by
  have he : 2 * (1 + B) ^ 2 * E + (2 * (1 + B) ^ 2 + 4 * (1 + B)) * E =
      (4 * (1 + B) ^ 2 + 4 * (1 + B)) * E := by ring
  rw [← he]
  exact ⟨by simpa only [inner_sub_right] using jet_sub hR hD,
    by simpa only [inner_add_right] using jet_add hR hD⟩

private theorem parent_chord_bound (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {s : StepState n G G'} {o : G'} {h : RowOf G ⊕ G'} (hh : h ∈ X.rows s.B s.m)
    (ho : X.IsRowAt h o) (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hM : 1000 * (X.g.side : ℝ) + 1000 ≤ X.M)
    {Klarge : ℝ} (hl : X.toStepData.IsLarge 2 Klarge) {x : G}
    (hx : X.T.dist (X.T.blockBase X.g X.T' o) x ≤ X.M / 100) :
    ‖(X.parent s.V x : Amb n) - s.V o‖ ≤ 32 * X.big * X.u := by
  have hp := parent_local_chord X hg hc hh ho hgood hM hx
  have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have hMd : (X.M : ℝ) / 100 / X.g.side ≤ X.M :=
    (div_le_self (by positivity) hside).trans (by linarith [Nat.cast_nonneg (α := ℝ) X.M])
  have hbig : 1 + (X.M : ℝ) / 100 / X.g.side ≤ X.big := by
    have hp := hl.one_le_p
    unfold StepData.big
    linarith
  calc
    _ ≤ _ := hp
    _ ≤ 16 * X.big * (2 * X.u) := by
      have hu' : 0 ≤ X.u' := hl.ratioU.1.le.trans hl.ratioU.2.1
      have hb : 0 ≤ X.big := zero_le_one.trans hl.normal.big
      gcongr
      exact hl.ratioU.2.2
    _ = _ := by ring

private theorem normal_step_local {A : ℕ → ℝ} {c B C : ℝ}
    (hg : X.g.IsRegular A) (hc : X.T.IsCoarse X.g X.T') (ha : X.O.avg = X.g.avg)
    (hc₀ : X.S.c₀ ≤ 1) (hc' : 0 ≤ c) (hB : 0 ≤ B) (hK : X.O.IsBounded X.g c B)
    (hC : 1 ≤ C)
    (hspin : ∀ (G : Type) (V : Config G n) (x : G) (e q : Sph n) (u d : ℝ),
      0 ≤ u → u ≤ 1 → u ≤ d → ‖(V x : Amb n) - e‖ ≤ d → ‖(q : Amb n) - e‖ ≤ d →
      JetAt 8 u (fun v => inner ℝ (e : Amb n) ((v x : Amb n) - e)) V (C * d ^ 2) ∧
      JetAt 8 u (fun v => inner ℝ (e : Amb n) (tang (v x : Amb n) q)) V (C * d ^ 2))
    {Klarge : ℝ} (hl : X.toStepData.IsLarge 2 Klarge)
    (hM : 1000 * (X.g.side : ℝ) + 1000 ≤ X.M)
    (hKu : 0 < X.Kc * X.u) (hu' : X.u' ≤ 1) (hsmall : 3 * X.Kc * X.u < 1)
    (s : StepState n G G') (o : G') (h : RowOf G ⊕ G')
    (hBreg : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hsmallreg : X.IsSmall s (wide X.g X.T' X.M 1 {o}))
    (hf : ∀ x ∈ X.fixed s.B s.m, X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 1 {o} →
      X.turnSq s.V s.q x < (X.Kc * X.u) ^ 2)
    (hh : h ∈ X.rows s.B s.m) (ho : X.IsRowAt h o) :
    let d := (64 + 6 * X.Kc) * X.big * X.u
    let E := C * d ^ 2
    JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n) (X.phys s.B s.q V h -
      X.affineAt {s with V := V} (X.coord V s.q) h)) s.V
      ((4 * (1 + B) ^ 2 + 4 * (1 + B)) * E) ∧
    JetAt 8 X.u' (fun V => inner ℝ (s.V o : Amb n) (X.phys s.B s.q V h +
      X.affineAt {s with V := V} (X.coord V s.q) h)) s.V
      ((4 * (1 + B) ^ 2 + 4 * (1 + B)) * E) := by
  dsimp only
  let d := (64 + 6 * X.Kc) * X.big * X.u
  let E := C * d ^ 2
  let e := s.V o
  have hu := hl.ratioU.1.le
  have hu'₀ := hu.trans hl.ratioU.2.1
  have hbig : 1 ≤ X.big := hl.normal.big
  have hKc : 0 ≤ X.Kc := (pos_of_mul_pos_left hKu hu).le
  have hd₁ : 32 * X.big * X.u ≤ d := by
    dsimp [d]
    gcongr
    linarith
  have hd₂ : 6 * X.Kc * X.u ≤ d := by
    dsimp [d]
    calc
      _ ≤ (6 * X.Kc) * X.big * X.u :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hbig) hu
      _ ≤ _ := by gcongr; linarith
  have hd : X.u' ≤ d := by
    refine hl.ratioU.2.2.trans ?_
    exact (show 2 * X.u ≤ 32 * X.big * X.u by
      apply mul_le_mul_of_nonneg_right _ hu; linarith).trans hd₁
  have hd₀ : 0 ≤ d := hu'₀.trans hd
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hparent (x : G) (hx : X.T.dist (X.T.blockBase X.g X.T' o) x ≤ X.M / 100) :
      ‖(X.parent s.V x : Amb n) - e‖ ≤ 32 * X.big * X.u :=
    parent_chord_bound X hg.lawful hc hh ho hgood hM hl hx
  have hq (x : G) (hx : X.T.dist (X.T.blockBase X.g X.T' o) x ≤ X.M / 100) :
      ‖(s.q x : Amb n) - e‖ ≤ d := by
    have hq := local_input_chord X hg.lawful hc hM hBreg hsmallreg hf hKu.le hx
    refine (norm_sub_le_norm_sub_add_norm_sub _ (X.parent s.V x : Amb n) _).trans
      ((add_le_add hq (hparent x hx)).trans ?_)
    dsimp [d]
    have h₁ : 3 * X.Kc * X.u ≤ 3 * X.Kc * X.big * X.u := by
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hbig) hu
    nlinarith [mul_nonneg (show 0 ≤ 32 + 3 * X.Kc by positivity)
      (mul_nonneg (zero_le_one.trans hbig) hu)]
  have hparentJ (x : G) (hx : X.T.dist (X.T.blockBase X.g X.T' o) x ≤ X.M / 100) :=
    (hspin G' s.V (X.T.blockOf X.g X.T' x) e (s.q x) X.u' d hu'₀ hu' hd
      ((hparent x hx).trans hd₁) (hq x hx))
  have hV (Y : G') (hY : X.T.dist (X.T.blockBase X.g X.T' o)
      (X.T.blockBase X.g X.T' Y) ≤ X.M / 100) :
      JetAt 8 X.u' (fun V => inner ℝ (e : Amb n) ((V Y : Amb n) - e)) s.V E := by
    have h := (hparentJ (X.T.blockBase X.g X.T' Y) hY).1
    rw [blockOf_base hg.lawful hc] at h
    exact h
  have hQ (x : G) (hx : X.T.dist (X.T.blockBase X.g X.T' o) x ≤ X.M / 100) :
      JetAt 8 X.u' (fun _ => inner ℝ (e : Amb n) ((s.q x : Amb n) - e)) s.V E :=
    jet_mono (fixed_normal_bound e (s.q x) hd₀ (hq x hx))
      (le_mul_of_one_le_left (sq_nonneg _) hC)
  have hobs (Y : s.B) (hY : h = Sum.inr Y) :
      JetAt 8 X.u' (fun V => inner ℝ (e : Amb n) ((X.quad s.B s.q V).obs Y))
        s.V (2 * E) := by
    have hYo : (Y : G') = o := by
      rw [hY] at ho
      exact ho
    obtain ⟨v, hv, hdist⟩ := chosen_near X hg e s.q o hsmall
      (fun k hk => by
        have hk' := block_site_near X hg.lawful (o := o) hM hk
        have hq := local_input_chord X hg.lawful hc hM hBreg hsmallreg hf hKu.le hk'
        simpa only [e, StepOn.parent, LiftFlatScore.blockOf_siteOf hg.lawful X.T X.T' hc o hk]
          using hq)
    have hV₀ := (hspin G' s.V o e e X.u' d hu'₀ hu' hd (by simpa [e] using hd₀)
      (by simpa using hd₀)).1
    have hv₀ := jet_mono (fixed_normal_bound (G := G') (V := s.V) (r := 8) (u := X.u')
      e v hd₀ (hdist.trans (by linarith))) (le_mul_of_one_le_left (sq_nonneg d) hC)
    have hJ := jet_sub hV₀ hv₀
    rw [two_mul]
    simpa only [StepOn.quad, StepOn.energyIn, hYo, ← hv, inner_sub_right, sub_sub_sub_cancel_right]
      using hJ
  have hR := normal_phys_bound X s o h hg.lawful hc ho hM (fun _ => s.q)
    hc₀ hc' hB hK hE hQ hV hobs
  have hp := normal_phys_bound X s o h hg.lawful hc ho hM X.parent
    hc₀ hc' hB hK hE (fun x hx => (hparentJ x hx).1) hV
    (fun Y _ => by
      simp only [StepOn.quad, StepOn.energyIn, chosen_parent X hg hc, sub_self, inner_zero_right]
      exact jet_mono (jet_const (0 : ℝ)) (by simp; positivity))
  have hlocal (x : G) (hx : X.rowK h x ≠ 0) :
      X.T.dist (X.T.blockBase X.g X.T' o) x ≤ X.M / 100 :=
    site_near_row X hg.lawful hc ho hM (rowK_place X hg.lawful hc ha hx)
  have hD := normal_affine_row X hE hp (rowK_sum X hc₀ hB hc' hK hg hc ha h)
    (fun x _ hx => (hparentJ x (hlocal x hx)).2)
    (fun x hx hxK => fixed_coord_jet X hKu
      (hf x hx (parent_mem_wide X hg.lawful hc hM (hlocal x hxK))) (hparentJ x (hlocal x hxK)).2)
  exact normal_pair X hR hD

private theorem scale_small (X : StepData) {K : ℝ} (hl : X.IsLarge 2 K)
    (hK : 4 ≤ K) (hKc : 1 ≤ X.Kc) (hK' : 24 * X.Kc ≤ K) :
    0 < X.Kc * X.u ∧ X.u' ≤ 1 ∧ 3 * X.Kc * X.u < 1 := by
  have hK₀ : 0 ≤ K := by linarith
  have hKp : 0 < K := by linarith
  have heps : 0 ≤ X.eps := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hbig := hl.normal.big
  have hpb : X.p ≤ X.big := by
    unfold StepData.big
    linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hpb' := hpb.trans (le_self_pow₀ hbig (by decide : (2 : ℕ) ≠ 0))
  have huK : K * X.u ≤ 2 := by
    calc
      _ ≤ K * (2 * (X.eps * X.p)) := mul_le_mul_of_nonneg_left hl.window.2 hK₀
      _ = 2 * (K * X.p * X.eps) := by ring
      _ ≤ 2 * (K * X.big ^ 2 * X.eps) := by gcongr
      _ ≤ _ := by linarith [hl.small]
  have huK' := mul_le_mul_of_nonneg_left hl.ratioU.2.2 hK₀
  have hu' : X.u' ≤ 1 := by
    apply le_of_mul_le_mul_left _ hKp
    linarith
  have hsmall := mul_le_mul_of_nonneg_right hK' hl.ratioU.1.le
  exact ⟨mul_pos (zero_lt_one.trans_le hKc) hl.ratioU.1, hu', by linarith⟩

end SquareNormal

/-- Quadratic normal parts of both the sum and the difference of the two row vectors. -/
theorem SquareErrorNormal.proof_of (hS : LargeStep.Stmt) : SquareErrorNormal.Stmt := by
  intro n Cl hn hCl
  obtain ⟨C, hC, hspin⟩ := SquareNormal.normal_spin_bounds n
  obtain ⟨P₀, hS⟩ := hS n 2 Cl hn
  refine ⟨2, 2, P₀, ?_⟩
  intro L hL σ a
  refine ⟨1, le_rfl, fun W _ => ⟨1, le_rfl, ?_⟩⟩
  intro Kc hKc
  let K := max 1 ((4 * (1 + Cl.B) ^ 2 + 4 * (1 + Cl.B)) * C * (64 + 6 * Kc) ^ 2)
  let Klarge : ℝ := 1000 * (5 * (L : ℝ)) + 1000 + 24 * (Kc + 1)
  have hKlarge : 4 ≤ Klarge := by dsimp [Klarge]; linarith [Nat.cast_nonneg (α := ℝ) L]
  refine ⟨K, le_max_left _ _, ?_⟩
  intro P hP
  obtain ⟨H₀, hS⟩ := hS P hP L hL Klarge (by linarith)
  refine ⟨H₀, ?_⟩
  intro H hH k hk X₀ hX 𝕜 _ G G' _ _ X r δ κ hData hR s o
  subst X₀
  have hl := hS H hH σ a W Kc k hk X.toStepData hX
  have hM : 1000 * (X.g.side : ℝ) + 1000 ≤ X.M := by
    refine le_trans ?_ hl.range.1
    rcases hX.side with hs | hs
    · rw [hs]
      dsimp [Klarge]
      linarith [Nat.cast_nonneg (α := ℝ) L]
    · rw [hs, Nat.cast_mul, Nat.cast_ofNat]
      dsimp [Klarge]
      linarith
  have hKc' : 1 ≤ X.Kc := hX.scaleK.symm ▸ hKc
  obtain ⟨hKu, hu', hsmall⟩ := SquareNormal.scale_small X.toStepData hl hKlarge hKc'
    (by
      rw [hX.scaleK]
      dsimp [Klarge]
      linarith [Nat.cast_nonneg (α := ℝ) L])
  refine ⟨hl.ratioU.1.le, ?_⟩
  intro hBreg hgood hsmallreg hf h hh ho
  obtain ⟨ε, κ₀, C₀, he, hreg, _⟩ := hX.kernels
  have hc₀ : X.S.c₀ ≤ 1 := by
    rw [he]
    exact hCl.c₀_lt.le
  have hp := SquareNormal.normal_step_local X hreg.grid hR.coarse hreg.step.2.2.1
    hc₀ hCl.c_pos.le hCl.B_pos.le hreg.bounded hC hspin hl hM hKu hu' hsmall
    s o h hBreg hgood hsmallreg hf hh ho
  have hle :
      (4 * (1 + Cl.B) ^ 2 + 4 * (1 + Cl.B)) *
        (C * ((64 + 6 * X.Kc) * X.big * X.u) ^ 2) ≤ K * X.big ^ 2 * X.u ^ 2 := by
    rw [hX.scaleK]
    calc
      _ = ((4 * (1 + Cl.B) ^ 2 + 4 * (1 + Cl.B)) * C * (64 + 6 * Kc) ^ 2) *
        X.big ^ 2 * X.u ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (sq_nonneg _)
  exact ⟨SquareNormal.jet_mono hp.1 hle, SquareNormal.jet_mono hp.2 hle⟩

end SigmaModel



module

public import SigmaModel.Proofs.Screen.PairScore.Localise
public import SigmaModel.Proofs.Screen.PairScore.ProfileEnergy

/-! Proof of ScreenPairScore, l.scr.pair/ii at L5909–L5913 and L5917–L5970. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open FormCalc Bg ScreenPairScore

private theorem tile_budget_bound (hSub : CostSub.Stmt) (hTrace : TraceRatioBounds.Stmt)
    {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) {K : ℝ} (hK : 0 < K)
    {χ : Amb 2 → ℝ} (hχ : IsScreenCutoff χ)
    (hHole : ScreenHole.Stmt)
    {β : ℝ} {B : ℕ → ℝ} {J t w k j : ℕ}
    (hs : IsScreenScaleData n L J K β B) (hJk : J ≤ k) (hj : j ≤ J)
    (hb : IsScreenBox t w (L^k)) (a : Site t w)
    (A A' : Fin n × Fin n) (hA : A ∈ planes n) (hA' : A' ∈ planes n)
    (P : TileData t w) (hX : P.X = square a (L^k))
    (hD : P.D ∈ screenTiles P.X a (L^j)) (hr : P.r = L^J) (_hℓ : P.ℓ = L^j)
    (v : ℝ) (hv : Real.exp 1 * screenProfileInner (L^J : ℕ) (1/100) ≤ v)
    (hf : IsScreenScoreProfile P.X (L^J) (screenProfileInner (L^J : ℕ) (1/100))
      v χ P.y P.f P.d)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β P.X) = μ)
    (hM : screenTraceBound L (L^J) J β B P.X μ < ⊤) :
    let Ch := Classical.choose (hHole n L hn hL K χ hK hχ)
    let Cp := Classical.choose (profile_energy χ hχ)
    let Cl := Classical.choose (ScreenLogTelescope.proof L hL)
    let M := (screenTraceBound L (L^J) J β B P.X μ).toReal
    Integrable (P.budget β A A' L j) μ ∧
      (∫ η, P.budget β A A' L j η ∂μ) ≤
        (16*(1+(L : ℝ))^2*((n : ℝ)-1)*Ch + 50*n*(Cp/2)*K^2) * Cl *
          M * screenLog (L^J : ℕ) ((L : ℝ)^j)^2 / β * (P.D.card * P.d) := by
  intro Ch Cp Cl M
  have hprof := Classical.choose_spec (profile_energy χ hχ)
  have hCp : 0 < Cp := hprof.1
  have hLog := Classical.choose_spec (ScreenLogTelescope.proof L hL)
  have hCl : 0 < Cl := hLog.1
  have hlog := hLog.2 J j
  rw [min_eq_right hj] at hlog
  have hP := hprof.2 t w (L^k) (L^J) a P.y hb (pow_pos (by omega) _) v hv P.f P.d
    (hX ▸ hf)
  have hd := hP.1
  have hDir : ∑ x : P.X, ∑ z : P.X, bondCount Subtype.val x z * (P.f x - P.f z)^2 ≤
      Cp*P.d := by rw [hX]; exact hP.2
  have hHole' := Classical.choose_spec (hHole n L hn hL K χ hK hχ)
  have hCh : 0 < Ch := hHole'.1
  have hole := hHole'.2
  have hβ : 0 < β := zero_lt_one.trans_le hs.1
  have hM' : 1 ≤ M := by
    have he : (1 : ℝ≥0∞) ≤ screenTraceBound L (L^J) J β B P.X μ := le_sup_left
    exact_mod_cast ENNReal.toReal_mono hM.ne he
  have hD' : ∃ b, P.D = square b (L^j) := by
    obtain ⟨z, _, he⟩ := Finset.mem_image.mp hD
    unfold costCell at he
    exact ⟨_, he.symm⟩
  obtain ⟨b,hbD⟩ := hD'
  have hsm : IsScreenBox t w (L^j) := by
    have h := Nat.pow_le_pow_right (by omega : 0 < L) (hj.trans hJk)
    refine ⟨by positivity, hb.2.1.imp id (fun hb => ?_), hb.2.2.imp id (fun hb => ?_)⟩
    all_goals omega
  have hscale (m : ℕ) (hm : m ≤ j) :
      Integrable (P.scaleProduct β A A' L j m) μ ∧
      (∫ η, P.scaleProduct β A A' L j m η ∂μ) ≤
        (((n : ℝ)-1)*Ch)*M*P.d*P.D.card/β *
          screenLog (L^J : ℕ) ((L : ℝ)^(j-m))^2 := by
    let i := j-m
    have hi : i ≤ J := (Nat.sub_le ..).trans hj
    have hBi := (hs.2.2 i hi).1
    have hhole (a' : Site t w) (ha' : square a' (L^i) ⊆ P.D) :
        (∫ η, (β*traceRatio β ((L : ℝ)^i/B i) a' (L^i) η) *
          screenScalarInverse β P.I η (fun _ => 1)
            (screenBoxScore β P.X (planeGen A.1 A.2) P.f) (fun _ => (L : ℝ)^i) ∂μ)
          ≤ Ch*M*screenLog (L^J : ℕ) ((L : ℝ)^i)^2*P.d := by
      have he := P.child_collar ha'
      have hE : P.E = screenBall (square a (L^k)) P.y (8*((L^J : ℕ) : ℝ)) := by
        simp [TileData.E,hX,hr]
      have h := hole β B J hs t w k hJk hb a P.y a' i hi
        (hE ▸ he.1) (hE ▸ he.2) v P.f P.d hv (hX ▸ hf) A hA μ (hX ▸ hμ) (hX ▸ hM)
      simpa only [← hX, TileData.I, TileData.E, hr, M, Ch, Nat.cast_pow] using h.2
    have hsc := P.scale_product hSub hTrace hn hβ hBi hL (Nat.sub_le j m) hsm b hbD
      A A' hA' μ hμ (Ch*M*screenLog (L^J : ℕ) ((L : ℝ)^i)^2*P.d) hhole
    refine ⟨hsc.1,hsc.2.trans_eq ?_⟩
    ring
  have hvar := averaged_variance (by omega) hβ P.X A hA P.f P.profile_zero μ hμ
  have hvar' : ∫ q, screenBoxScore β P.X (planeGen A.1 A.2) P.f q^2 ∂μ ≤ β*(Cp/2)*P.d :=
    hvar.trans ((mul_le_mul_of_nonneg_left hDir (by positivity : 0 ≤ β/2)).trans_eq (by ring))
  have hc : 0 ≤ (n : ℝ)-1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h := P.budget_average (by omega) hβ hK hL hj hs.2.1 A A' μ hμ M
    (((n : ℝ)-1)*Ch) (Cp/2) Cl hM' (by positivity) (by positivity) hCl hd hscale hvar' hlog
  exact ⟨h.1,h.2.trans_eq (by ring)⟩

private theorem assemble_tile_budgets (hcut : CutoffFamily.Stmt) (hrest : HodgeRestrict.Stmt)
    (hdual : HodgeNormDual.Stmt) (hRot : RotationScore.Stmt) (hC : FormComplexify.Stmt)
    {n L J j t w : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) (hj : j ≤ J)
    {β : ℝ} (hβ : 0 < β) (X : Finset (Site t w))
    (T : Finset (Finset (Site t w))) (P : T → TileData t w)
    (hX : ∀ i, (P i).X = X) (hℓ : ∀ i, (P i).ℓ = L^j)
    (hD : ∀ i, (P i).D = i.val) (hcard : ∀ i, (P i).D.card = (P i).ℓ^2)
    (hne : ∀ i, (P i).D.Nonempty)
    (hdis : ∀ i i', i ≠ i' → Disjoint (P i).D (P i').D)
    (A A' : Fin n × Fin n) (hA' : A' ∈ planes n)
    (f : Finset (Site t w) → Site t w → ℝ) (d : Finset (Site t w) → ℝ)
    (hf : ∀ i, (P i).f = f i.val) (hd : ∀ i, (P i).d = d i.val)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ)
    (Q : ℝ)
    (hbudget : ∀ i, Integrable ((P i).budget β A A' L j) μ ∧
      (∫ η, (P i).budget β A A' L j η ∂μ) ≤ Q * ((P i).D.card * (P i).d)) :
    let V := fun q (I' : Idx (Site t w) n 1) =>
      (↑(∑ D ∈ T, if (I' 0).1 ∈ D then
          screenBoxScore β X (planeGen A.1 A.2) (f D) q *
            rotField (planeGen A'.1 A'.2) q (I' 0).1 (I' 0).2 else 0) : ℂ)
    (∫ η, screenBoxInverse β ((L : ℝ)^J) X V η ∂μ) ≤
      306*Q*∑ D ∈ T, (D.card : ℝ)*d D := by
  intro V
  have he : V = fun q I' => ∑ i : T, scoreField (P i).D X β
      (planeGen A.1 A.2) (planeGen A'.1 A'.2) (P i).f q I' := by
    funext q I'
    simp only [V, scoreField, hD, hf, Complex.ofReal_sum]
    rw [← Finset.sum_attach T, Finset.univ_eq_attach]
  rw [he]
  have h := localise_tiles hcut hrest hdual hRot hC hn hβ hL hj X P hX hℓ hcard hne hdis
    A A' hA' μ hμ (fun i => (hbudget i).1)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset T)) (fun i _ => (hbudget i).2)
  refine h.trans ((mul_le_mul_of_nonneg_left hsum (by norm_num : 0 ≤ (306 : ℝ))).trans_eq ?_)
  rw [← Finset.mul_sum]
  have hsum' : (∑ i : T, ((P i).D.card : ℝ) * (P i).d) =
      ∑ D ∈ T, (D.card : ℝ)*d D := by
    simp only [hD, hd, ← Finset.sum_attach T]
    rfl
  rw [hsum']
  ring

private theorem prepare_family {L J k j t w : ℕ} (hL : 2 ≤ L)
    (hj : j ≤ J) (hJk : J ≤ k) (hb : IsScreenBox t w (L^k))
    (a : Site t w) (χ : Amb 2 → ℝ) (hχ : IsScreenCutoff χ) {v : ℝ}
    (hv : Real.exp 1 * screenProfileInner (L^J : ℕ) (1/100) ≤ v)
    (T : Finset (Finset (Site t w))) (y : Finset (Site t w) → Site t w)
    (f : Finset (Site t w) → Site t w → ℝ) (d : Finset (Site t w) → ℝ)
    (hT : T ⊆ screenTiles (square a (L^k)) a (L^j))
    (hprofile : ∀ D ∈ T, y D ∈ D ∧ IsScreenScoreProfile (square a (L^k)) (L^J)
      (screenProfileInner (L^J : ℕ) (1/100)) v χ (y D) (f D) (d D)) :
    ∃ P : T → TileData t w,
      (∀ i, (P i).X = square a (L^k)) ∧ (∀ i, (P i).ℓ = L^j) ∧
      (∀ i, (P i).r = L^J) ∧ (∀ i, (P i).D = i.val) ∧ (∀ i, (P i).y = y i.val) ∧
      (∀ i, (P i).f = f i.val) ∧ (∀ i, (P i).d = d i.val) ∧
      (∀ i, (P i).D.card = (P i).ℓ^2) ∧ (∀ i, (P i).D.Nonempty) ∧
      (∀ i i', i ≠ i' → Disjoint (P i).D (P i').D) := by
  have hℓr : L^j ≤ L^J := Nat.pow_le_pow_right (by omega) hj
  have hr : 0 < L^J := pow_pos (by omega) _
  have hℓ : 0 < L^j := pow_pos (by omega) _
  have ht : t = 0 ∨ 3 ≤ t := hb.2.1.imp id (fun h => by omega)
  have hw : w = 0 ∨ 3 ≤ w := hb.2.2.imp id (fun h => by omega)
  have hg (i : T) := tile_geometry hL (hj.trans hJk) hb a (hT i.property)
  have hp (i : T) := profile_support hχ hr hv ht hw (hprofile i.val i.property).2
  let P (i : T) : TileData t w :=
    ⟨square a (L^k),i.val,y i.val,L^j,L^J,f i.val,d i.val,hℓ,hℓr,
      (hprofile i.val i.property).1,(hg i).2.2.2,
      profile_margin hr hv (hprofile i.val i.property).2,(hp i).1,(hp i).2⟩
  refine ⟨P,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,fun _ => rfl,fun i => (hg i).2.1,fun i => ⟨(P i).y,(P i).center_mem⟩,?_⟩
  intro i i' he
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  exact he (Subtype.ext (((hg i).2.2.1 x hx).symm.trans ((hg i').2.2.1 x hx')))

theorem ScreenPairScore.proof_of (hcut : CutoffFamily.Stmt) (hrest : HodgeRestrict.Stmt)
    (hdual : HodgeNormDual.Stmt) (hRot : RotationScore.Stmt) (hC : FormComplexify.Stmt)
    (hSub : CostSub.Stmt) (hTrace : TraceRatioBounds.Stmt) (hHole : ScreenHole.Stmt) :
    ScreenPairScore.Stmt := by
  classical
  intro n L hn hL K χ hK hχ
  let Ch := Classical.choose (hHole n L hn hL K χ hK hχ)
  have hCh : 0 < Ch := (Classical.choose_spec (hHole n L hn hL K χ hK hχ)).1
  let Cp := Classical.choose (profile_energy χ hχ)
  have hCp : 0 < Cp := (Classical.choose_spec (profile_energy χ hχ)).1
  let Cl := Classical.choose (ScreenLogTelescope.proof L hL)
  have hCl : 0 < Cl := (Classical.choose_spec (ScreenLogTelescope.proof L hL)).1
  let C := (16*(1+(L : ℝ))^2*((n : ℝ)-1)*Ch + 50*n*(Cp/2)*K^2)*Cl
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨306*C, by positivity, ?_⟩
  intro β B J hs t w k j hJk hj hb a A A' hA hA' X r₀ ℓ u v hv T y f d hT hprofile μ _ hμ M hM V
  have hβ : 0 < β := zero_lt_one.trans_le hs.1
  obtain ⟨P,hPX,hPℓ,hPr,hPD,hPy,hPf,hPd,hcard,hne,hdis⟩ :=
    prepare_family hL hj hJk hb a χ hχ hv T y f d hT hprofile
  have hbudget (i : T) :
      Integrable ((P i).budget β A A' L j) μ ∧
      (∫ η, (P i).budget β A A' L j η ∂μ) ≤
        C*M.toReal*screenLog r₀ ℓ^2/β*((P i).D.card*(P i).d) := by
    have hpr : IsScreenScoreProfile (P i).X (L^J) (screenProfileInner (L^J : ℕ) (1/100))
        v χ (P i).y (P i).f (P i).d := by
      rw [hPX i,hPy i,hPf i,hPd i]
      exact (hprofile i.val i.property).2
    have h := tile_budget_bound hSub hTrace hn hL hK hχ hHole
      hs hJk hj hb a A A' hA hA' (P i) (hPX i) (by rw [hPX,hPD]; exact hT i.property)
      (hPr i) (hPℓ i) v hv hpr μ (by rw [hPX]; exact hμ)
      (by rw [hPX]; exact hM)
    have h' := h.2
    dsimp only at h'
    rw [hPX i] at h'
    refine ⟨h.1, h'.trans_eq ?_⟩
    dsimp [C,r₀,ℓ,M,Ch,Cp,Cl]
    push_cast
    ring
  have hh := assemble_tile_budgets hcut hrest hdual hRot hC hn hL hj hβ X T P
    hPX hPℓ hPD hcard hne hdis A A' hA' f d hPf hPd μ hμ
    (C*M.toReal*screenLog r₀ ℓ^2/β) hbudget
  dsimp only at hh
  rw [Nat.cast_pow]
  exact hh.trans_eq (by simp only [r₀, Nat.cast_pow]; ring)

end SigmaModel





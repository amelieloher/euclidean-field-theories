module

public import SigmaModel.Proofs.FieldLimit.ValueAnchor.History
public import SigmaModel.Proofs.Drift.SetupExists.Closed.RegularSetupExists
public import SigmaModel.Proofs.Cost.AngleChord.Closed.CostAngleChord
public import SigmaModel.Proofs.Spin.Means.Closed.SpinMeanCloseness
public import SigmaModel.Proofs.Mob.Normalizer.Direction
public import SigmaModel.Proofs.Loc.PrefixExtension.Margin
public import SigmaModel.Proofs.Excess.Slope.Bump
public import SigmaModel.Proofs.FieldLimit.Patch.Patch
public import SigmaModel.Statements.FieldLimit.Values

/-! FieldValueAnchor (L7935–L7937, L7954–L7958).
Subtract the ancestor in the dyadic observation law, transfer the local tests,
and use positivity and mass preservation of the localized weights. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

open FieldValueAnchor in
theorem FieldValueAnchor.proof_of (hDirection : MobDirectionCloseness.Stmt)
    (hTransfer : FieldTransfer.Stmt) : FieldValueAnchor.Stmt := by
  intro n hn
  obtain ⟨φ, hφ⟩ := exists_isBump
  obtain ⟨Ag, F, cg, cs, Cst, Ls, hcg, hcs, hCst, hLs, setup⟩ :=
    RegularSetupExists.proof n hn φ hφ
  obtain ⟨Ld, hLd, dir⟩ := hDirection n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lc, hLc, cost⟩ := CostAngleChord.proof n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lm, hLm, spin⟩ := SpinMeanCloseness.proof n hn φ hφ F
  obtain ⟨Q, hQ, scale⟩ := FieldScale.proof n hn
  let L₀ := max 4 (max Ls (max Ld (max Lc Lm)))
  refine ⟨L₀, by simp [L₀], ?_⟩
  intro L _ hL hdy a ha
  have hL4 : 4 ≤ L := by dsimp [L₀] at hL; omega
  have hL2 : 2 ≤ L := by omega
  have hLr : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨K, A, σ, κ, Cfree, O, ε, hA, rules, P₀, hP₀, setup⟩ :=
    setup L (by dsimp [L₀] at hL; omega) hdy
  obtain ⟨D₀, hD₀, setup⟩ := setup P₀ le_rfl
  obtain ⟨Hs, M₀, hHs, hM₀, setup⟩ := setup D₀ le_rfl
  obtain ⟨Hd, hHd, dir⟩ := dir L (by dsimp [L₀] at hL; omega) hdy
    K A σ (by linarith only [hA]) rules κ Cfree O ε P₀ D₀ M₀ hP₀ hM₀
  obtain ⟨Hc, hHc, cost⟩ := cost L (by dsimp [L₀] at hL; omega) hdy
    K A σ (by linarith only [hA]) rules κ Cfree O ε P₀ D₀ M₀ hP₀ hM₀
  let H := max Hs (max Hd Hc)
  have hH : 2 ≤ H := hHs.trans (le_max_left ..)
  obtain ⟨c₀, hc₀, dir⟩ := dir H (by simp [H, le_max_iff])
  obtain ⟨βt, Ct, hβt, hCt, transfer⟩ := hTransfer n hn a ha
  let β₀ := max H βt
  refine ⟨β₀, c₀, by dsimp [β₀]; linarith only [le_max_left H βt, hH], hc₀, ?_⟩
  intro c hc ζ h ρ hζ hh hρ p hp
  have hc' : 0 < c := hc₀.trans_le hc
  let pp := Real.toNNReal (8*p)
  have hpp : 1 ≤ pp := by exact_mod_cast (show 1 ≤ (pp : ℝ) by
    simp [pp, Real.coe_toNNReal _ (by linarith only [hp] : 0 ≤ 8*p)]; linarith only [hp])
  obtain ⟨Cd, Pd, hCd, hPd, dir⟩ := dir c hc ρ hρ (8*p) 2 (by linarith only [hp]) (by norm_num)
  obtain ⟨Cg, Pg, hCg, hPg, cost⟩ := cost H (by simp [H, le_max_iff])
    (8*p) (by linarith only [hp])
  obtain ⟨Cs, Ps, hCs, hPs, spin⟩ := spin L (by dsimp [L₀] at hL; omega) hdy
    K σ A P₀ D₀ H M₀ (by linarith only [hA]) 1 pp le_rfl hpp
  let Pper := max 5 (max Pd (max Pg Ps))
  have hPper : 1 ≤ Pper := by dsimp [Pper]; linarith [le_max_left (5 : ℝ) (max Pd (max Pg Ps))]
  obtain ⟨Bd, hBd, dir⟩ := dir Pper (by simp [Pper, le_max_iff])
  obtain ⟨Bg', hBg', cost⟩ := cost Pper (by simp [Pper, le_max_iff])
  obtain ⟨Bs', hBs', spin⟩ := spin Pper (by simp [Pper, le_max_iff])
  obtain ⟨Bext, hBext, ext⟩ := LocPrefixExtension.proof n L hn hL2 (max 3 A)
    (le_max_left ..) P₀ D₀ M₀ H hM₀.le hH 1 1 one_pos one_pos Pper
    (by dsimp [Pper]; linarith [le_max_left (5 : ℝ) (max Pd (max Pg Ps))])
  obtain ⟨Be, hBe, small⟩ := MobTelescope.small_epsilon c hc'
  obtain ⟨Bpatch, hBpatch, patch⟩ := FieldPatch.proof n L hn hL4 hdy H a Pper hH ha hPper
  obtain ⟨Ca, Banc, hCa, hBanc, ancestor⟩ := FieldAncestor.proof n L hn hL4 hdy H hH
  obtain ⟨Tr, hTr, rounded⟩ := FieldSplit.rounded_strength hn hL2
  let U := max Bs' (max Bg' (max Bext (2*M₀+2)))
  let M := max 64 (max H (max Bpatch (max Banc (max Tr (max (4*U) (max Bd Be))))))
  have hM : 64 ≤ M := le_max_left ..
  let Klog := (Real.log 100 / Real.log 2 + 2) / Real.log L + 1 / Real.log 2
  let F₁ := Ct * (2 * ((Cd+4*Cs) / Real.sqrt (Real.log 2) + Cg * Real.sqrt (8*Klog)))
  let F₂ := 2*Ct*Cd / Real.log 2 + F₁^2
  let C := max 1 (max F₁ F₂)
  refine ⟨C, M, by dsimp [C]; linarith only [le_max_left (1 : ℝ) (max F₁ F₂)],
    by linarith only [hM], ?_⟩
  intro β R _ r B range S hS k m
  obtain ⟨hβ₀, hR, hRa, hr, hB, hrem⟩ := range
  have hβH : H ≤ β := (le_max_left ..).trans hβ₀
  have hβt' : βt ≤ β := (le_max_right ..).trans hβ₀
  have hBH : H ≤ B := (show H ≤ M by simp [M, le_max_iff]).trans hB
  obtain ⟨hkN, hmlo, hmhi, b₀, hb₀, _, hBb, hgap, _⟩ :=
    scale L hL2 H hH β r B hBH hrem
  have hbk : b₀ = S k := isRemaining_unique hn hb₀ (hS k le_rfl)
  subst b₀
  have hB64 : 64 ≤ B := hM.trans hB
  have hm2 : 2 ≤ m := by
    apply le_trans _ hmlo
    exact le_min (by linarith only [hM.trans hr])
      (by
        have he : (64 : ℝ) ^ (1/6 : ℝ) = 2 := by
          rw [show (64 : ℝ) = 2^6 by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
          norm_num
        rw [← he]
        exact Real.rpow_le_rpow (by norm_num) hB64 (by norm_num))
  let d := ⌈Real.log (100*m^2) / Real.log L⌉₊
  let j := k+d
  have hkj : k ≤ j := Nat.le_add_right ..
  obtain ⟨hjN, hsize, b₁, bj, hb₁, hbj, hdiff, hshort⟩ :=
    ancestor β r B ((show Banc ≤ M by simp [M, le_max_iff]).trans hB) hrem
  change j ≤ gridTop n L H β at hjN
  have hbbj : b₁ = S k := isRemaining_unique hn hb₁ (hS k le_rfl)
  subst b₁
  obtain ⟨P, hP, hPdy, hPlo, hPhi, J, a₀, o, hjJ, hJN, hmargin, hbox,
    hdvd, hfit, _, _⟩ :=
    patch β r B ((show Bpatch ≤ M by simp [M, le_max_iff]).trans hB) hrem R hR hRa
  change j < J at hjJ
  let : NeZero P := ⟨by omega⟩
  obtain ⟨b, Bs, Y, hs⟩ := setup H (by simp [H, le_max_iff]) β hβH
  have hremS (i : ℕ) (hi : i ≤ gridTop n L H β) :=
    (hs.strength i hi).2.1
  have hpref (i : ℕ) (hi : i ≤ k) : Bs i = S i :=
    isRemaining_unique hn (hremS i (hi.trans hkN)) (hS i hi)
  have hbj' : Bs j = bj := isRemaining_unique hn (hremS j hjN) hbj
  obtain ⟨bJ, hbJ, hbJlo⟩ := hbox
  have hBJ : Bs J = bJ := isRemaining_unique hn (hremS J hJN) hbJ
  have hBjlo : B/4 ≤ Bs j := by
    rw [← hBJ] at hbJlo
    exact hbJlo.trans (SpinPredictionBounds.remaining_anti hn hL2 (hremS j hjN)
      (hremS J hJN) hjJ.le)
  have hU : U ≤ Bs j := by
    have h := (show 4*U ≤ M by simp [M, le_max_iff]).trans hB
    linarith only [h, hBjlo]
  have hUk : U ≤ Bs k := hU.trans
    (SpinPredictionBounds.remaining_anti hn hL2 (hremS k hkN) (hremS j hjN) hkj)
  have hsi (i : ℕ) (hi : i ≤ k) : B ≤ S i := hBb.trans
    (SpinPredictionBounds.remaining_anti hn hL2 (hS i hi) (hS k le_rfl) hi)
  have hsmall (i : ℕ) (hi : i ≤ k) : 1 < S i ∧ 3*c*mobEpsilon (S i) < 1/2 := by
    have he := (show Be ≤ M by simp [M, le_max_iff]).trans (hB.trans (hsi i hi))
    exact ⟨hBe.trans_le he, small _ he⟩
  obtain ⟨hsmooth, hunit⟩ := MobDirectionSmooth.proof n L hL2 ρ hρ c hc' S k hsmall
  have hmarginJ := hmargin j le_rfl (Bs j) (hremS j hjN)
  have hmarginK := hmargin k hkj (Bs k) (hremS k hkN)
  obtain ⟨J', hJ', hlag, hlong⟩ := ext β hβH Bs b
    (fun i hi => (hs.strength i hi).2) j J P P hP hP
    ((show Bext ≤ U by simp [U, le_max_iff]).trans hU) hmarginJ
  have hjJ' : j ≤ J' := by have := hlag j le_rfl; omega
  have hfitR : 4*L^j ≤ R := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ L) hjJ.le
    omega
  have hfitP : 2*L^j ≤ P := by
    have h1 := Nat.le_of_dvd (by omega : 0 < P) hdvd
    have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ L) (show j+1 ≤ J by omega)
    rw [pow_succ] at h2
    exact (by simpa only [mul_comm 2] using Nat.mul_le_mul_left (L^j) hL2 :
      2*L^j ≤ L^j*L).trans (h2.trans h1)
  have hpk : L^k ≤ L^j := Nat.pow_le_pow_right (by omega) hkj
  have hwin : MobRectWindow L (gridTop n L H β) k P P (Bs k) Pper :=
    ⟨hkN, hP, hP, by omega, by omega, J, hmarginK⟩
  have hdir (a : Site P P) := dir β b Bs Y hs k
    (by rw [hpref k le_rfl]; exact
      (show Bd ≤ M by simp [M, le_max_iff]).trans (hB.trans hBb)) P P hwin a
  simp only [direction_prefix ρ c k hpref, hpref k le_rfl] at hdir
  have hb : 1 ≤ S k := by linarith only [hB64, hBb]
  have hBb2 : S k ≤ 2*B := rounded ((show Tr ≤ M by simp [M, le_max_iff]).trans hB)
    hrem (hS k le_rfl) le_rfl
  have hbjl : S k / 8 ≤ Bs j := by linarith only [hBb2, hBjlo]
  have hBclose := (hs.strength k hkN).2.2
  rw [hpref k le_rfl] at hBclose
  have hBlarge := (show 2*M₀+2 ≤ U by simp [U, le_max_iff]).trans hUk
  rw [hpref k le_rfl] at hBlarge
  have haxisD := axis_noise_bound hBlarge hb hBclose hCs.le
  have hreg (i : ℕ) (hi : i < j) : (K.grid i).IsRegular Ag ∧ 0 < b i := by
    refine ⟨by rw [hs.grid]; exact rules.1, ?_⟩
    exact zero_lt_one.trans_le (Tools.one_le_strength
      (s := ⟨L,H,P₀,D₀,gridTop n L H β⟩)
      (Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L)) hH
      (hs.strength i (hi.le.trans hjN)).1)
  have hZ : 0 < mobAmplitude n β (Bs k) := by
    unfold mobAmplitude spinAmplitude
    have : 0 < Bs k := by rw [hpref k le_rfl]; linarith only [hb]
    have : 0 < β := by linarith only [hβH, hH]
    positivity
  have hdir' (a : Site P P) :
      eLpNorm (fun q => mobDirection (L := L) ρ c S k (ambient (mobCellSpins a q)) -
        meanDir q (square a (L^k))) (ENNReal.ofReal (8*p)) (torusLaw β P P n) ≤
        ENNReal.ofReal (Cd/(S k)^2) := by
    have h := hdir a
    rw [Real.rpow_neg (by linarith only [hb] : 0 ≤ S k), Real.rpow_two,
      ← div_eq_mul_inv] at h
    exact h
  obtain ⟨t, ht, htP, hcompat, hlocal⟩ :=
    history_moments (k := k) (d := d) (P := P) (s := ⟨L,H,P₀,D₀,gridTop n L H β⟩)
      (K := K) (B := Bs) (b := b) (S := S) (p := p) hn (by omega : 0 < L) hs.grid hjN
      (le_max_right 3 A) ((pow_dvd_pow L hjJ.le).trans hdvd)
      (fun i hi => (hlong i (hi.trans hjJ')).2.2.2.1)
      hreg (MobTelescope.remaining_zero hn (hremS 0 (Nat.zero_le _)))
      hZ haxisD hdir'
      (fun t' _ ht'P hadk => by
        have h := spin (gridTop n L H β) β b Bs Y κ Cfree (SpinMeanSetup.ofRegular hs)
          0 k (by simpa only [Nat.zero_add] using hkN)
          (by simpa only [Nat.zero_add] using
            (show Bs' ≤ U by simp [U, le_max_iff]).trans hUk) t' t'
          (by simpa only [Nat.zero_add] using hadk) (by
            simpa only [Nat.zero_add, ht'P] using hwin.2.2.2.2.2)
        let Paxis (l : ℕ) : Prop :=
          let X := rectChain (towerSide L t' l) (towerSide L t' l)
          SpinMeanAxes (n := n) K L 1 0 k β b Bs pp Cs X ∧
          ∀ (Y : Lattice) (line : Option (Fin 2 × Fin (L^k))),
            SpinLpLe (X.locHistoryLaw (n := n) K.grid b β l) pp
              (fun q => ‖spinMeanHarmonic 1 0 (L^k) (spinAmplitude n 1 (Bs 0) (Bs l))
                X Y line (q 0)‖ - 1) (Cs * spinNoise (b l)^2)
        have h' : Paxis (0+k) := h
        have h'' : Paxis k := by rwa [Nat.zero_add] at h'
        exact ⟨h''.1, fun Y => h''.2 Y none⟩)
      (fun t _ htP had => by
        have hshort' : (d : ℝ) ≤ 2 * Bs j ^ (2/3:ℝ) := by
          rw [hbj']
          simpa [j] using hshort
        exact cost β b Bs Y hs j (towerSide L t j) (towerSide L t j)
          (by rw [htP]; exact hP) (by rw [htP]; exact hP) had k d le_rfl
          ((show Bg' ≤ U by simp [U, le_max_iff]).trans hU)
          (by rw [htP]; exact ⟨J, hmarginJ⟩) hshort')
  let : NeZero t := ⟨ht.ne'⟩
  exact moments_finish (k := k) (d := d) (t := t) (m := m) (K := K)
    hn hL4 hp hm2 hs.grid hcompat hreg hb hbjl
    (by simpa [j, d] using hsize) (depth_bound hL4 hm2) hfitR
    (by rw [htP]; omega) hCd hCs.le hCg hCt.le hsmooth.continuous (fun q => (hunit q).1)
    hlocal (by
      let At (P' : ℕ) [NeZero P'] : Prop := ∀ (a : Site 0 0) (s : ℕ), 4*s ≤ R →
        ∀ (F : Config (square a s) n → ℝ) (q : ℝ), Measurable F → 1 ≤ q →
        eLpNorm (massRead (t := R) (w := R) Subtype.val F) (ENNReal.ofReal q)
          (torusLaw β R R n) ≤ ENNReal.ofReal Ct *
        eLpNorm (massRead (t := P') (w := P') Subtype.val F) (ENNReal.ofReal (4*q))
          (torusLaw β P' P' n)
      have key (P' : ℕ) [NeZero P'] (he : P' = P) : At P' := by
        subst P'
        exact transfer β hβt' R P hR hP hRa hPdy hPlo hPhi
      exact key _ htP) hζ hh

end SigmaModel


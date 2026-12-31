module

public import SigmaModel.Proofs.Count.TransferSmooth.StepBounds
public import SigmaModel.Proofs.Count.TransferSmooth.TowerData
public import SigmaModel.Proofs.Count.TransferSmooth.Distance
public import SigmaModel.Proofs.Step.Away.EnergyTerms
public import SigmaModel.Proofs.Count.TransferSmooth.Inputs

/-! # CountTransferSmooth (L7005–L7021, L7071–L7077, L7095–L7099). -/

public section

open scoped ENNReal

namespace SigmaModel

namespace CountTransfer

private theorem depth_strength {n L : ℕ} {H : ℝ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    (hH : 1 < H) (j : ℕ) : 1 < stepH n L H j := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hγ : 0 ≤ stiffGamma n L := by
    unfold stiffGamma
    exact div_nonneg (mul_nonneg (by linarith) hl) (by positivity)
  unfold stepH
  linarith [mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) j)]

private theorem raw_readout {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    [Nonempty (Sph n)] {e v : Amb n} (f : IsFrame e v) (X Y : StepData) (U : Periods G)
    (U' : Periods G') (s : StepScales n) (i : ℕ) (a : CountRemainder n G)
    (t η : ℝ) (ht : 0 ≤ t) (hη : 0 ≤ η) (hu : 0 < s.u (i+1))
    (hδ : 0 < s.δ (i+1)) (hprod : η*s.δ (i+1) ≤ t)
    (hd : countRawDistance false 32 f X Y U U' s i a ≤ ENNReal.ofReal η) :
    ((X.onPlane a.bulk).smoothOut - (Y.onPlane a.bulk).smoothOut).NormLe
        Periods.plane 7 (s.M (i+1)) (s.u (i+1)) 32 t ∧
      ((X.onTorus U U' a.smooth a.cover).smoothOut -
        (Y.onTorus U U' a.smooth a.cover).smoothOut).NormLe
        U' 7 (s.M (i+1)) (s.u (i+1)) 32 t := by
  rw [raw_distance_eq] at hd
  have hh := (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hδ))
    ENNReal.ofReal_ne_top).mp hd
  rw [← ENNReal.ofReal_mul hη] at hh
  have h := hh.trans (ENNReal.ofReal_le_ofReal hprod)
  exact ⟨normLe_of_smoothNorm_le hu ht _ ((le_max_left _ _).trans h),
    normLe_of_smoothNorm_le hu ht _ ((le_max_right _ _).trans h)⟩

private theorem restored_readout {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {e v : Amb n} (f : IsFrame e v) (X Y : StepData) (U : Periods G)
    (U' : Periods G') (s : StepScales n) (i : ℕ) (a : CountRemainder n G)
    (ε : ℝ) (hε : 0 ≤ ε) (hδ : 0 < s.δ (i+1))
    (hp : let R := X.restoration a.bulk f; let S := Y.restoration a.bulk f
      (R.smoothOn Periods.plane R.raw-S.smoothOn Periods.plane S.raw).NormLe
        Periods.plane 7 (s.M (i+1)) (s.u (i+1)) 32 (ε*s.δ (i+1)))
    (ht : let R := X.restoration a.bulk f; let S := Y.restoration a.bulk f
      (R.smoothOn U' (X.onTorus U U' a.smooth a.cover).smoothOut -
        S.smoothOn U' (Y.onTorus U U' a.smooth a.cover).smoothOut).NormLe
        U' 7 (s.M (i+1)) (s.u (i+1)) 32 (ε*s.δ (i+1))) :
    countRestoredDistance false f X Y U U' s i a ≤ ENNReal.ofReal ε := by
  rw [restored_distance_eq]
  apply (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hδ))
    ENNReal.ofReal_ne_top).mpr
  rw [← ENNReal.ofReal_mul hε]
  exact max_le (smoothNorm_le_of_normLe _ hp) (smoothNorm_le_of_normLe _ ht)

end CountTransfer

open CountTransfer in
private theorem smooth_transfer_frames (hRaw : BulkFrame @RawQ) (hEnergy : BulkFrame @EnergyQ)
    (hPoly : BulkFrame @PolyQ) (hGuard : BulkFrame @GuardQ) : CountTransferSmooth.Stmt := by
  refine ⟨32, le_rfl, ?_⟩
  apply CountContinuityFrame.map (CountContinuityFrame.and
    (CountContinuityFrame.and hRaw hEnergy) (CountContinuityFrame.and hPoly hGuard))
  intro n e v f T V Cl φ L H P Dl W Kc C₀ _ _ h
  obtain ⟨⟨⟨hn,hL,hH,⟨hcomparison⟩,cr,mr,Kr,_,hraw⟩,
    ⟨_,_,_,_,Ce,me,Ke,_,henergy⟩⟩,
    ⟨⟨_,_,_,_,cp,m,K,hK,hpoly⟩,⟨_,_,_,_,cg,mg,Kg,_,hguard⟩⟩⟩ := h
  intro j hj G G' _ _ _ _ U U' w w' hc hl hl' hww hm hm' ε hε
  let _ : Nonempty (Sph n) := ⟨tilt f 0⟩
  let u := stepU n L H P (j-1)
  let M := stepM n L H (j-1)
  let δ := stepDelta n L H Dl (j-1)
  let Bj := stepH n L H j
  let big : ℝ := 1 + stepM n L H j + stepP n L H P j
  have hu : 0 < u := stepU_pos (by omega) (by omega) hH _ _
  have hδ : 0 < δ := (CountRawTail.normalizers_pos (P := P) (D := Dl) hn hL hH j).1
  have hBj : 1 < Bj := depth_strength hn hL hH j
  have hM : 0 < M := Nat.ceil_pos.mpr
    (sq_pos_of_pos (Real.log_pos (depth_strength hn hL hH (j-1))))
  have hbig : 0 ≤ big := by
    have hp : 0 ≤ stepP n L H P j := Real.rpow_nonneg (Real.log_nonneg hBj.le) _
    dsimp [big]
    positivity
  obtain ⟨t,ht,htransfer⟩ := fixed_norm_transfer n M u Bj (|Ce| * u^2) (K*4*big^m)
    (2*u^2) (3*Bj+4+1) (ε*δ) turnCodes (by simp [turnCodes]) hM hu
    (by linarith) (by positivity) (by positivity) (by linarith) (by positivity)
  obtain ⟨i₀,hi₀⟩ := tower_data_near hcomparison t ht
  let η := t/(1+δ)
  have hη : 0 < η := by dsimp [η]; positivity
  have hprod : η*(1+δ) = t := by dsimp [η]; field_simp
  have hηt : η ≤ t := by nlinarith [mul_nonneg hη.le hδ.le]
  have hηδ : η*δ ≤ t := by nlinarith
  refine ⟨η,hη,i₀,?_⟩
  intro i hi hi' s b hb a ha X Y hd
  have hdepth : s.N - (i+1) = j-1 := by change i+j-(i+1) = j-1; omega
  have hdepth' : s.N - i = j := by change i+j-i = j; omega
  have hue : s.u (i+1) = u := by unfold StepScales.u u; rw [hdepth]
  have hMe : s.M (i+1) = M := by unfold StepScales.M M; rw [hdepth]
  have hde : s.δ (i+1) = δ := by unfold StepScales.δ δ; rw [hdepth]
  have hbr : Bj/2 ≤ b ∧ b ≤ 2*Bj := by
    have hh := hb
    change stepH n L H (s.N-i)/2 ≤ b ∧ b ≤ 2*stepH n L H (s.N-i) at hh
    rwa [hdepth'] at hh
  have hXsc : X.M' = M ∧ X.u' = u ∧ X.big = big := by
    refine ⟨hMe,hue,?_⟩
    change 1+(s.M i : ℝ)+s.p i = _
    simp only [StepScales.M,StepScales.p,hdepth']
    rfl
  have hYsc : Y.M' = M ∧ Y.u' = u ∧ Y.big = big := hXsc
  let R := X.restoration a.bulk f
  let S := Y.restoration a.bulk f
  have readRaw := hraw j hj G G' U U' w w' hc hl hl' hww hm hm' i hi' b hb a ha
  have readE := henergy j hj G G' U U' w w' hc hl hl' hww hm hm' i hi' b hb a ha
  have readP := hpoly j hj G G' U U' w w' hc hl hl' hww hm hm' i hi' b hb a ha
  have readG := hguard j hj G G' U U' w w' hc hl hl' hww hm hm' i hi' b hb a ha
  have hR := make_smoothStep f X a.bulk (X.onTorus U U' a.smooth a.cover)
    M u Bj big Ce K m hu hM hBj
    (by linarith) hbr hXsc hbig (readRaw T (.inl rfl)) (readE T (.inl rfl))
    (readP T (.inl rfl)) (readG T (.inl rfl))
  have hS := make_smoothStep f Y a.bulk (Y.onTorus U U' a.smooth a.cover)
    M u Bj big Ce K m hu hM hBj
    (by linarith) hbr hYsc hbig (readRaw V (.inr rfl)) (readE V (.inr rfl))
    (readP V (.inr rfl)) (readG V (.inr rfl))
  obtain ⟨hRs,hSs,hc₀,hroot,hcoef⟩ := hi₀ i hi s b W Kc f a.bulk
  have hs : ‖R.strength-S.strength‖ ≤ t := by
    apply le_trans _ hηt
    exact (ENNReal.ofReal_le_ofReal_iff hη.le).mp ((le_max_right _ _).trans hd)
  obtain ⟨hrawP,hrawT⟩ := raw_readout f X Y U U' s i a t η ht.le hη.le
    (by rwa [hue]) (by rwa [hde]) (by rwa [hde]) ((le_max_left _ _).trans hd)
  rw [hMe,hue] at hrawP hrawT
  have htrans {J : Type} [AddCommGroup J] (T₀ : Periods J) (F H : TermFamily ℂ n J)
      (hF : F.IsLocal T₀ 7 u) (hH' : H.IsLocal T₀ 7 u)
      (hD : (F-H).NormLe T₀ 7 M u 32 t) :=
    htransfer R S hR hS rfl hRs hSs hc₀ (fun _ => rfl)
      (fun _ _ _ => rfl) hroot hcoef hs hrawP T₀ F H hF hH' hD
  obtain ⟨A,hA⟩ := hR.raw
  obtain ⟨B,hB⟩ := hS.raw
  have hp := htrans Periods.plane R.raw S.raw
    ((TermFamily.isRegular_iff _).mp hA).2.1 ((TermFamily.isRegular_iff _).mp hB).2.1 hrawP
  obtain ⟨A',hA'⟩ := (readRaw T (.inl rfl)).2
  obtain ⟨B',hB'⟩ := (readRaw V (.inr rfl)).2
  change TermFamily.IsRegular _ U' 8 X.M' X.u' 32 A' at hA'
  change TermFamily.IsRegular _ U' 8 Y.M' Y.u' 32 B' at hB'
  rw [hXsc.1,hXsc.2.1] at hA'
  rw [hYsc.1,hYsc.2.1] at hB'
  have htor := htrans U' _ _
    ((TermFamily.isRegular_iff _).mp (regular_order (r' := 7) (by decide) hu.le hA')).2.1
    ((TermFamily.isRegular_iff _).mp (regular_order (r' := 7) (by decide) hu.le hB')).2.1 hrawT
  apply restored_readout f X Y U U' s i a ε hε.le (by rwa [hde])
  · rwa [hMe,hue,hde]
  · rwa [hMe,hue,hde]

open CountTransfer in
theorem CountTransferSmooth.proof : CountTransferSmooth.Stmt :=
  smooth_transfer_frames (raw_frame expLogInput) (energy_frame EnergyTerms.proof)
    (polynomial_frame nominalInput) (guard_frame expLogInput largeInput)

end SigmaModel

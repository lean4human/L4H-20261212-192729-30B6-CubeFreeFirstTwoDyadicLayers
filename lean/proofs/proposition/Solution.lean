import Target

private instance layerDecidable {m k : ℕ} (x : ZMod m) : Decidable (CubeLayer k x) := by
  unfold CubeLayer
  dsimp only
  split <;> infer_instance

private theorem layer_zero {n : ℕ} [NeZero (2 * n)] (x : ZMod (2 * n)) :
    CubeLayer 0 x ↔ x.val % 2 = 1 := by
  have h : 1 ≤ padicValNat 2 (2 * n) :=
    (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) (NeZero.ne _)).1 (by
      simp)
  unfold CubeLayer
  rw [ite_eq_left (by omega : 0 < padicValNat 2 (2 * n))]
  simp only [pow_zero, one_dvd, zero_add, pow_one, true_and, Nat.dvd_iff_mod_eq_zero]
  omega

private theorem layer_one {n : ℕ} [NeZero (2 * n)] (y : ZMod (2 * n)) :
    CubeLayer 1 y ↔ y.val % 2 = 0 ∧ (n % 2 = 0 → y.val % 4 = 2) := by
  have h : 1 ≤ padicValNat 2 (2 * n) :=
    (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) (NeZero.ne _)).1 (by
      simp)
  have h₂ : 2 ≤ padicValNat 2 (2 * n) ↔ n % 2 = 0 := by
    rw [← Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) (NeZero.ne (2 * n)),
      Nat.dvd_iff_mod_eq_zero]
    omega
  unfold CubeLayer
  by_cases hn : n % 2 = 0
  · have hr := h₂.mpr hn
    rw [ite_eq_left (by omega : 1 < padicValNat 2 (2 * n))]
    change (2 ∣ y.val ∧ ¬ 4 ∣ y.val) ↔ _
    simp only [Nat.dvd_iff_mod_eq_zero]
    omega
  · have hr : padicValNat 2 (2 * n) = 1 := by
      have := mt h₂.mp hn
      omega
    rw [ite_eq_right (by omega : ¬1 < padicValNat 2 (2 * n)), hr]
    simp [hn, Nat.dvd_iff_mod_eq_zero]

private theorem double_val {n : ℕ} [NeZero (2 * n)] (x : ZMod (2 * n)) :
    ((2 : ZMod (2 * n)) * x).val = 2 * (x.val % n) := by
  calc
    ((2 : ZMod (2 * n)) * x).val = ((↑(2 * x.val) : ZMod (2 * n))).val := by
      rw [Nat.cast_mul, Nat.cast_two, ZMod.natCast_zmod_val]
    _ = _ := by rw [ZMod.val_natCast, Nat.mul_mod_mul_left]

private theorem double_maps {n : ℕ} [NeZero (2 * n)] {x : ZMod (2 * n)}
    (hx : CubeLayer 0 x) : CubeLayer 1 ((2 : ZMod (2 * n)) * x) := by
  rw [layer_zero] at hx
  rw [layer_one, double_val]
  refine ⟨by omega, fun hn => ?_⟩
  have hn' : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hn
  have h := Nat.mod_mod_of_dvd x.val hn'
  omega

private theorem triple_layer {n : ℕ} [NeZero (2 * n)] (x : ZMod (2 * n)) :
    CubeLayer 0 ((3 : ZMod (2 * n)) * x) ↔ CubeLayer 0 x := by
  have hv : ((3 : ZMod (2 * n)) * x).val = (3 * x.val) % (2 * n) := by
    rw [← ZMod.val_natCast]
    congr 1
    rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  rw [layer_zero, layer_zero, hv, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)]
  omega

private theorem double_preimages {n : ℕ} [NeZero (2 * n)] {x y : ZMod (2 * n)}
    (hy : y.val % 2 = 0) :
    (2 : ZMod (2 * n)) * x = y ↔ x.val = y.val / 2 ∨ x.val = y.val / 2 + n := by
  have hxlt := ZMod.val_lt x
  have hylt := ZMod.val_lt y
  have hyhalf : y.val / 2 < n := by omega
  have hmod : x.val % n = y.val / 2 ↔
      x.val = y.val / 2 ∨ x.val = y.val / 2 + n := by
    by_cases hx : x.val < n
    · rw [Nat.mod_eq_of_lt hx]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ x.val),
        Nat.mod_eq_of_lt (by omega : x.val - n < n)]
      omega
  rw [← (ZMod.val_injective (2 * n)).eq_iff, double_val, ← hmod]
  omega

private theorem double_fiber {n : ℕ} [NeZero (2 * n)] {y : ZMod (2 * n)}
    (hy : CubeLayer 1 y) :
    (Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer 0 x ∧ (2 : ZMod (2 * n)) * x = y)).card =
      if n % 2 = 0 then 2 else 1 := by
  classical
  have hy' := (layer_one y).mp hy
  have hylt := ZMod.val_lt y
  let a : ZMod (2 * n) := (y.val / 2 : ℕ)
  let b : ZMod (2 * n) := (y.val / 2 + n : ℕ)
  have ha : a.val = y.val / 2 := ZMod.val_natCast_of_lt (by omega)
  have hb : b.val = y.val / 2 + n := ZMod.val_natCast_of_lt (by omega)
  have hnpos := Nat.pos_of_ne_zero (NeZero.ne (2 * n))
  have hab : a ≠ b := by
    intro h
    have h' := congrArg ZMod.val h
    omega
  have hmem (x : ZMod (2 * n)) :
      (CubeLayer 0 x ∧ (2 : ZMod (2 * n)) * x = y) ↔
        x.val % 2 = 1 ∧ (x = a ∨ x = b) := by
    rw [layer_zero, double_preimages hy'.1,
      ← (ZMod.val_injective (2 * n)).eq_iff (a := x) (b := a),
      ← (ZMod.val_injective (2 * n)).eq_iff (a := x) (b := b), ha, hb]
  by_cases hn : n % 2 = 0
  · have hy4 := hy'.2 hn
    have haodd : a.val % 2 = 1 := by omega
    have hbodd : b.val % 2 = 1 := by omega
    have heq : (Finset.univ.filter (fun x : ZMod (2 * n) =>
        CubeLayer 0 x ∧ (2 : ZMod (2 * n)) * x = y)) = {a, b} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · exact And.right
      · rintro (rfl | rfl)
        · exact ⟨haodd, Or.inl rfl⟩
        · exact ⟨hbodd, Or.inr rfl⟩
    simp [heq, Finset.card_pair hab, hn]
  · by_cases hao : a.val % 2 = 1
    · have hbo : b.val % 2 ≠ 1 := by omega
      have heq : (Finset.univ.filter (fun x : ZMod (2 * n) =>
          CubeLayer 0 x ∧ (2 : ZMod (2 * n)) * x = y)) = {a} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, Finset.mem_singleton]
        constructor
        · rintro ⟨ho, rfl | rfl⟩
          · rfl
          · exact (hbo ho).elim
        · rintro rfl
          exact ⟨hao, Or.inl rfl⟩
      simp [heq, hn]
    · have hbo : b.val % 2 = 1 := by omega
      have heq : (Finset.univ.filter (fun x : ZMod (2 * n) =>
          CubeLayer 0 x ∧ (2 : ZMod (2 * n)) * x = y)) = {b} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, Finset.mem_singleton]
        constructor
        · rintro ⟨ho, rfl | rfl⟩
          · exact (hao ho).elim
          · rfl
        · rintro rfl
          exact ⟨hbo, Or.inr rfl⟩
      simp [heq, hn]

private theorem count_double {n : ℕ} [NeZero (2 * n)] (A : Finset (ZMod (2 * n))) :
    ((Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer 0 x ∧
      (2 : ZMod (2 * n)) * x ∈ A)).card) =
      (A.filter (CubeLayer 1)).card * (if n % 2 = 0 then 2 else 1) := by
  classical
  have hmaps : Set.MapsTo (fun x : ZMod (2 * n) => (2 : ZMod (2 * n)) * x)
      ↑(Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer 0 x ∧
        (2 : ZMod (2 * n)) * x ∈ A)) ↑(A.filter (CubeLayer 1)) := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨hx'.2, double_maps hx'.1⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_const_nat
  intro y hy
  have hy' := Finset.mem_filter.mp hy
  have heq : (((Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer 0 x ∧
      (2 : ZMod (2 * n)) * x ∈ A)).filter (fun x => (2 : ZMod (2 * n)) * x = y))) =
      Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer 0 x ∧
        (2 : ZMod (2 * n)) * x = y) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨h, _⟩, e⟩ => ⟨h, e⟩, fun ⟨h, e⟩ => ⟨⟨h, e ▸ hy'.1⟩, e⟩⟩
  rw [heq, double_fiber hy'.2]

private theorem count_triple {n : ℕ} [NeZero (2 * n)] (h₃ : ¬ 3 ∣ 2 * n)
    (A : Finset (ZMod (2 * n))) :
    (Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer 0 x ∧
      (3 : ZMod (2 * n)) * x ∈ A)).card = (A.filter (CubeLayer 0)).card := by
  classical
  let u := ZMod.unitOfCoprime 3 ((Nat.Prime.coprime_iff_not_dvd
    (by decide : Nat.Prime 3)).mpr h₃)
  have hu : (u : ZMod (2 * n)) = 3 := by simp [u, ZMod.coe_unitOfCoprime]
  have hinv (y : ZMod (2 * n)) : (3 : ZMod (2 * n)) * (↑(u⁻¹) * y) = y := by
    rw [← hu, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  apply Finset.card_nbij (fun x => (3 : ZMod (2 * n)) * x)
  · intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨hx'.2, (triple_layer x).mpr hx'.1⟩
  · intro x _ y _ h
    have hc := congrArg (fun z : ZMod (2 * n) => ↑(u⁻¹) * z) h
    simpa only [← hu, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul] using hc
  · intro y hy
    have hy' := Finset.mem_filter.mp hy
    refine ⟨↑(u⁻¹) * y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hinv y⟩
    refine ⟨(triple_layer _).mp ?_, ?_⟩
    · rw [hinv]
      exact hy'.2
    · rw [hinv]
      exact hy'.1

private theorem triple_bound {n : ℕ} [NeZero (2 * n)] (h₃ : ¬ 3 ∣ 2 * n)
    (A : Finset (ZMod (2 * n))) (hA : ProjectiveCubeFree A) :
    2 * (A.filter (CubeLayer 0)).card +
      (A.filter (CubeLayer 1)).card * (if n % 2 = 0 then 2 else 1) ≤
        2 * (Finset.univ.filter (CubeLayer (m := 2 * n) 0)).card := by
  classical
  let L := Finset.univ.filter (CubeLayer (m := 2 * n) 0)
  let I : ZMod (2 * n) → ℕ := fun x => if x ∈ A then 1 else 0
  have hpoint (x : ZMod (2 * n)) : I x + I (2 * x) + I (3 * x) ≤ 2 := by
    have hc : x ∈ A → 2 * x ∈ A → 3 * x ∈ A → False := by
      intro hx hx₂ hx₃
      apply hA
      refine ⟨x, x, x, hx, hx, hx, ?_, ?_, ?_, ?_⟩
      · simpa only [two_mul] using hx₂
      · simpa only [two_mul] using hx₂
      · simpa only [two_mul] using hx₂
      · convert hx₃ using 1
        ring
    unfold I
    by_cases hx : x ∈ A <;> by_cases hx₂ : 2 * x ∈ A <;>
      by_cases hx₃ : 3 * x ∈ A <;>
      simp_all
  have hcount (f : ZMod (2 * n) → ZMod (2 * n)) :
      (∑ x ∈ L, I (f x)) =
        (Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer 0 x ∧ f x ∈ A)).card := by
    unfold I L
    simp only [Finset.sum_boole, Finset.filter_filter, Nat.cast_id]
  have hself : (∑ x ∈ L, I x) = (A.filter (CubeLayer 0)).card := by
    change (∑ x ∈ L, I (id x)) = _
    rw [hcount id]
    congr 1
    ext x
    simp [and_comm]
  have hsum := Finset.sum_le_sum (s := L) (fun x _ => hpoint x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  change (∑ x ∈ L, I x) + (∑ x ∈ L, I ((2 : ZMod (2 * n)) * x)) +
    (∑ x ∈ L, I ((3 : ZMod (2 * n)) * x)) ≤ _ at hsum
  rw [hself, hcount (fun x => 2 * x), hcount (fun x => 3 * x),
    count_double A, count_triple h₃ A, Finset.sum_const_nat (fun _ _ => rfl)] at hsum
  dsimp only [L] at hsum
  omega

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro m _ hm h₃ A hA
  obtain ⟨n, hn⟩ := hm
  have hm' : m = 2 * n := by omega
  clear hn
  subst m
  let L₀ := (Finset.univ.filter (CubeLayer (m := 2 * n) 0)).card
  let L₁ := (Finset.univ.filter (CubeLayer (m := 2 * n) 1)).card
  let k : ℕ := if n % 2 = 0 then 2 else 1
  have hcards : L₀ = L₁ * k := by
    simpa [L₀, L₁, k] using count_double (Finset.univ : Finset (ZMod (2 * n)))
  have hnpos := Nat.pos_of_ne_zero (NeZero.ne (2 * n))
  have hL₀ : 0 < L₀ := by
    apply Finset.card_pos.mpr
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (layer_zero _).mpr ?_⟩⟩
    rw [ZMod.val_one'' (by omega : 2 * n ≠ 1)]
  have hL₁ : 0 < L₁ := by
    by_contra! h
    simp [show L₁ = 0 by omega] at hcards
    omega
  have hk : 0 < k := by unfold k; split <;> decide
  have hrL₀ : 0 < (L₀ : ℝ) := by exact_mod_cast hL₀
  have hrL₁ : 0 < (L₁ : ℝ) := by exact_mod_cast hL₁
  have hrk : 0 < (k : ℝ) := by exact_mod_cast hk
  have hrCards : (L₀ : ℝ) = (L₁ : ℝ) * (k : ℝ) := by exact_mod_cast hcards
  have hraw : (2 : ℝ) * ((A.filter (CubeLayer 0)).card : ℝ) +
      ((A.filter (CubeLayer 1)).card : ℝ) * (k : ℝ) ≤ 2 * (L₀ : ℝ) := by
    exact_mod_cast triple_bound h₃ A hA
  have hdensity (i : ℕ) : CubeLayerDensity A i =
      ((A.filter (CubeLayer i)).card : ℝ) /
        (Finset.univ.filter (CubeLayer (m := 2 * n) i)).card := by
    unfold CubeLayerDensity
    congr 1 <;> congr 1 <;> congr 1 <;> apply Finset.filter_congr_decidable
  rw [hdensity 0, hdensity 1]
  change 2 * (((A.filter (CubeLayer 0)).card : ℝ) / L₀) +
    (((A.filter (CubeLayer 1)).card : ℝ) / L₁) ≤ 2
  have hrewrite : ((A.filter (CubeLayer 1)).card : ℝ) / L₁ =
      (((A.filter (CubeLayer 1)).card : ℝ) * (k : ℝ)) / L₀ := by
    rw [hrCards]
    field_simp
  rw [hrewrite, ← mul_div_assoc, ← add_div]
  exact (div_le_iff₀ hrL₀).mpr hraw

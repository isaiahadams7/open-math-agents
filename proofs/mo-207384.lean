import OMAStatements.S_mo_207384

namespace OMA207384

abbrev V := ZMod 3 × ZMod 3
abbrev A := V ≃ᵃ[ZMod 3] V

def Dl : V ≃ₗ[ZMod 3] V :=
  (LinearEquiv.neg (ZMod 3)).prodCongr (LinearEquiv.refl (ZMod 3) (ZMod 3))

def sw : V ≃ₗ[ZMod 3] V := LinearEquiv.prodComm (ZMod 3) (ZMod 3) (ZMod 3)

def rho : FreeGroup ℕ →* (V ≃ₗ[ZMod 3] V) :=
  FreeGroup.lift (fun n => if n = 0 then sw else Dl)

def Hs : Subgroup (FreeGroup ℕ) :=
  Subgroup.closure {g | ∃ n : ℕ, n ≠ 0 ∧
    (g = FreeGroup.of n ^ 2 ∨ g = FreeGroup.of 0 * FreeGroup.of n ^ 3 * (FreeGroup.of 0)⁻¹)}

def S : Subgroup A where
  carrier := {g | ∀ p : V, (g p).1 = p.1}
  mul_mem' := by
    intro g h hg hh p
    show (g (h p)).1 = p.1
    rw [hg, hh]
  one_mem' := fun p => rfl
  inv_mem' := by
    intro g hg p
    have := hg (g⁻¹ p)
    rw [← this]
    show (g (g.symm p)).1 = p.1
    rw [AffineEquiv.apply_symm_apply]

lemma aff (e : A) (p : V) : e p = e.linear p + e 0 := by
  have := e.map_vadd 0 p
  simpa using this

lemma arith3 : ∀ a b : ZMod 3, a + b + b + b = a := by decide

lemma keyY (Y : A) (hY : Y.linear = Dl) : Y ^ 2 ∈ S := by
  intro p
  rw [pow_two]
  show (Y (Y p)).1 = p.1
  rw [aff Y (Y p), aff Y p, hY]
  simp [Dl]

lemma keyX (X Y : A) (hX : X.linear = sw) (hY : Y.linear = Dl) : X * Y ^ 3 * X⁻¹ ∈ S := by
  intro p
  obtain ⟨q, rfl⟩ : ∃ q, X q = p := ⟨X.symm p, X.apply_symm_apply p⟩
  have e : (X * Y ^ 3 * X⁻¹) (X q) = X (Y (Y (Y q))) := by
    have : X⁻¹ (X q) = q := X.symm_apply_apply q
    rw [pow_succ, pow_two]
    show X (Y (Y (Y (X⁻¹ (X q))))) = _
    rw [this]
  rw [e, aff X (Y (Y (Y q))), aff X q, hX, aff Y (Y (Y q)), aff Y (Y q), aff Y q, hY]
  simp [Dl, sw]
  exact arith3 _ _

lemma key (φ : FreeGroup ℕ →* A) (hφ : ∀ g, (φ g).linear = rho g) :
    ∀ h ∈ Hs, φ h ∈ S := by
  have : Hs ≤ S.comap φ := by
    unfold Hs
    rw [Subgroup.closure_le]
    rintro g ⟨n, hn, rfl | rfl⟩
    · show φ _ ∈ S
      rw [map_pow]
      apply keyY
      rw [hφ]; simp [rho, hn]
    · show φ _ ∈ S
      rw [map_mul, map_mul, map_pow, map_inv]
      apply keyX
      · rw [hφ]; simp [rho]
      · rw [hφ]; simp [rho, hn]
  exact fun h hh => this hh

lemma gen : Subgroup.closure ((Hs : Set (FreeGroup ℕ)) ∪ {FreeGroup.of 0}) = ⊤ := by
  rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨n, rfl⟩
  set K := Subgroup.closure ((Hs : Set (FreeGroup ℕ)) ∪ {FreeGroup.of 0})
  have h0 : FreeGroup.of 0 ∈ K := Subgroup.subset_closure (Or.inr rfl)
  by_cases hn : n = 0
  · subst hn; exact h0
  have h2 : FreeGroup.of n ^ 2 ∈ K :=
    Subgroup.subset_closure (Or.inl (Subgroup.subset_closure ⟨n, hn, Or.inl rfl⟩))
  have h3 : FreeGroup.of 0 * FreeGroup.of n ^ 3 * (FreeGroup.of 0)⁻¹ ∈ K :=
    Subgroup.subset_closure (Or.inl (Subgroup.subset_closure ⟨n, hn, Or.inr rfl⟩))
  have h3' : FreeGroup.of n ^ 3 ∈ K := by
    have := K.mul_mem (K.mul_mem (K.inv_mem h0) h3) h0
    simpa [mul_assoc] using this
  have : FreeGroup.of n = FreeGroup.of n ^ 3 * (FreeGroup.of n ^ 2)⁻¹ := by group
  show FreeGroup.of n ∈ K
  rw [this]
  exact K.mul_mem h3' (K.inv_mem h2)

end OMA207384

open OMA207384 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207384.main) := by
  intro hmain
  obtain ⟨ι, b, i, hi⟩ := hmain Hs gen
  classical
  let s : ι → A := fun j => (rho (b j)).toAffineEquiv
  have H1 : ∀ T : A, T.linear = LinearEquiv.refl _ _ → T * s i ∈ S := by
    intro T hT
    let φ : FreeGroup ℕ →* A := b.lift (fun j => if j = i then T * s j else s j)
    have hφ : (AffineEquiv.linearHom).comp φ = rho := by
      apply b.ext_hom
      intro j
      have hj : φ (b j) = if j = i then T * s j else s j := by simp [φ]
      rw [MonoidHom.comp_apply, hj]
      split_ifs
      · rw [map_mul]
        show T.linear * (s j).linear = _
        rw [hT]
        rfl
      · rfl
    have h := key φ (fun g => DFunLike.congr_fun hφ g) (b i) hi
    have hj : φ (b i) = T * s i := by simp [φ]
    rwa [hj] at h
  have h0 : s i ∈ S := by simpa using H1 1 rfl
  have h1 := H1 (AffineEquiv.constVAdd (ZMod 3) V ((1, 0) : V)) rfl
  have hT := (S.mul_mem_cancel_right h0).1 h1
  have := hT (0, 0)
  simp at this

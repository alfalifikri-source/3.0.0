package com.infinitywar.weapons;

import net.kyori.adventure.text.Component;
import net.kyori.adventure.text.format.NamedTextColor;
import net.kyori.adventure.text.format.TextDecoration;
import net.kyori.adventure.text.serializer.plain.PlainTextComponentSerializer;
import org.bukkit.Bukkit;
import org.bukkit.Color;
import org.bukkit.FluidCollisionMode;
import org.bukkit.Location;
import org.bukkit.Material;
import org.bukkit.NamespacedKey;
import org.bukkit.Particle;
import org.bukkit.Sound;
import org.bukkit.World;
import org.bukkit.attribute.Attribute;
import org.bukkit.attribute.AttributeInstance;
import org.bukkit.attribute.AttributeModifier;
import org.bukkit.block.Block;
import org.bukkit.boss.BarColor;
import org.bukkit.boss.BarStyle;
import org.bukkit.boss.BossBar;
import org.bukkit.command.Command;
import org.bukkit.command.CommandSender;
import org.bukkit.command.TabExecutor;
import org.bukkit.configuration.ConfigurationSection;
import org.bukkit.configuration.file.YamlConfiguration;
import org.bukkit.enchantments.Enchantment;
import org.bukkit.entity.EnderPearl;
import org.bukkit.entity.Entity;
import org.bukkit.entity.Item;
import org.bukkit.entity.LivingEntity;
import org.bukkit.entity.Player;
import org.bukkit.entity.Projectile;
import org.bukkit.entity.TNTPrimed;
import org.bukkit.entity.WitherSkull;
import org.bukkit.entity.Wolf;
import org.bukkit.event.EventHandler;
import org.bukkit.event.EventPriority;
import org.bukkit.event.Listener;
import org.bukkit.event.block.Action;
import org.bukkit.event.block.BlockBreakEvent;
import org.bukkit.event.entity.EntityDamageByEntityEvent;
import org.bukkit.event.entity.EntityDamageEvent;
import org.bukkit.event.entity.EntityDropItemEvent;
import org.bukkit.event.entity.EntityShootBowEvent;
import org.bukkit.event.entity.ItemDespawnEvent;
import org.bukkit.event.entity.PlayerDeathEvent;
import org.bukkit.event.inventory.CraftItemEvent;
import org.bukkit.event.inventory.InventoryClickEvent;
import org.bukkit.event.inventory.InventoryDragEvent;
import org.bukkit.event.inventory.InventoryType;
import org.bukkit.event.inventory.PrepareAnvilEvent;
import org.bukkit.event.inventory.PrepareItemCraftEvent;
import org.bukkit.event.player.PlayerDropItemEvent;
import org.bukkit.event.player.PlayerInteractEvent;
import org.bukkit.event.player.PlayerItemConsumeEvent;
import org.bukkit.event.player.PlayerJoinEvent;
import org.bukkit.inventory.CraftingInventory;
import org.bukkit.inventory.EquipmentSlot;
import org.bukkit.inventory.EquipmentSlotGroup;
import org.bukkit.inventory.ItemStack;
import org.bukkit.inventory.PlayerInventory;
import org.bukkit.inventory.Recipe;
import org.bukkit.inventory.ShapelessRecipe;
import org.bukkit.inventory.meta.ItemMeta;
import org.bukkit.persistence.PersistentDataContainer;
import org.bukkit.persistence.PersistentDataType;
import org.bukkit.plugin.java.JavaPlugin;
import org.bukkit.potion.PotionEffect;
import org.bukkit.potion.PotionEffectType;
import org.bukkit.scheduler.BukkitRunnable;
import org.bukkit.util.RayTraceResult;
import org.bukkit.util.Vector;

import java.io.File;
import java.io.IOException;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.EnumMap;
import java.util.HashMap;
import java.util.Iterator;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;
import java.util.UUID;
import java.util.concurrent.ConcurrentHashMap;

public class InfinityWeapons extends JavaPlugin implements Listener, TabExecutor {

    private NamespacedKey opKey;
    private NamespacedKey maceKey;
    private NamespacedKey killCountKey;
    private NamespacedKey enchantSnapKey;
    private NamespacedKey customNameKey;
    private NamespacedKey projectileBypassKey;
    private NamespacedKey projectileGlowKey;
    private NamespacedKey godMaceModelKey;
    private NamespacedKey spearSpeedKey;
    private NamespacedKey opSwordHealthKey;
    private NamespacedKey opAxeHealthKey;

    private final List<NamespacedKey> registeredRecipeKeys = new ArrayList<>();

    // Persistent Season 2 state (saved in data.yml)
    private File dataFile;
    private YamlConfiguration dataConfig;
    private final Map<String, Integer> activeOpCounts = new ConcurrentHashMap<>();
    private final Set<String> craftedOnceTypes = ConcurrentHashMap.newKeySet();
    private final Map<UUID, PlayerStats> seasonStats = new ConcurrentHashMap<>();

    // Runtime combat/tracking state
    private final Set<UUID> godMaceEntities = ConcurrentHashMap.newKeySet();
    private final Map<UUID, Material> playerLastWeapon = new ConcurrentHashMap<>();
    private final Map<UUID, UUID> attackerLastTarget = new ConcurrentHashMap<>();
    private final Map<UUID, Map<UUID, Integer>> playerComboHits = new ConcurrentHashMap<>();
    private final Map<UUID, Integer> targetProtectionShredPercent = new ConcurrentHashMap<>();
    private final Map<UUID, BleedState> activeBleeds = new ConcurrentHashMap<>();
    private final Map<UUID, Map<RodMode, Long>> rodCooldowns = new ConcurrentHashMap<>();
    private final Map<UUID, RodMode> playerRodModes = new ConcurrentHashMap<>();
    private final Map<UUID, List<Location>> playerStasisChambers = new ConcurrentHashMap<>();
    private final Map<String, Long> antiFarmPairs = new ConcurrentHashMap<>();
    private final Map<UUID, CombatTag> combatTags = new ConcurrentHashMap<>();
    private final Map<UUID, Integer> playerOpKillstreaks = new ConcurrentHashMap<>();
    private final Map<UUID, Double> playerAxeBonusHealth = new ConcurrentHashMap<>();
    private final List<VelocityClampZone> clampZones = new ArrayList<>();

    // BossBars
    private BossBar godMaceBossBar = null;
    private Location godMaceObtainLoc = null;
    private int godMaceBossTicksRemaining = 0;

    private final List<TrackedBossBar> craftedBossBars = new ArrayList<>();

    // Grace period (end epoch millis)
    private long graceEndMs = 0L;

    private static final double ROD_MAX_RANGE = 500.0;
    private static final double MAX_LAUNCH_VY = 2.25;
    private static final double MAX_LAUNCH_VH = 2.0;
    private static final double MAX_AXE_BONUS_HEALTH = 20.0; // Base 20 + 20 = 40 HP (20 hearts total!)

    public enum RodMode {
        STAB_SHOT("stabshot", "Stab Shot"),
        NUKE("nuke", "Nuke"),
        WITHER("wither", "Wither Cannon"),
        DOG("dog", "Dog Cannon");

        public final String key;
        public final String displayName;

        RodMode(String key, String displayName) {
            this.key = key;
            this.displayName = displayName;
        }

        public RodMode next() {
            RodMode[] vals = values();
            return vals[(ordinal() + 1) % vals.length];
        }

        public static RodMode fromKey(String s) {
            if (s == null) return null;
            String low = s.toLowerCase(Locale.ROOT);
            for (RodMode m : values()) {
                if (m.key.equals(low)) return m;
            }
            return null;
        }
    }

    private static class PlayerStats {
        String name;
        int opKills;
        int opStrips;

        PlayerStats(String name, int opKills, int opStrips) {
            this.name = name;
            this.opKills = opKills;
            this.opStrips = opStrips;
        }
    }

    private static class CombatTag {
        final UUID attackerId;
        final long timestampMs;

        CombatTag(UUID attackerId, long timestampMs) {
            this.attackerId = attackerId;
            this.timestampMs = timestampMs;
        }
    }

    private static class TrackedBossBar {
        final BossBar bar;
        final int totalTicks;
        int remainingTicks;

        TrackedBossBar(BossBar bar, int totalTicks) {
            this.bar = bar;
            this.totalTicks = totalTicks;
            this.remainingTicks = totalTicks;
        }
    }

    private static class VelocityClampZone {
        final UUID worldId;
        final Location center;
        final double radius;
        int ticksRemaining;

        VelocityClampZone(UUID worldId, Location center, double radius, int ticksRemaining) {
            this.worldId = worldId;
            this.center = center;
            this.radius = radius;
            this.ticksRemaining = ticksRemaining;
        }
    }

    private static class BleedState {
        final UUID attackerId;
        int remainingTicks;
        int ticksUntilNextHit;

        BleedState(UUID attackerId) {
            this.attackerId = attackerId;
            this.remainingTicks = 12;
            this.ticksUntilNextHit = 100;
        }
    }

    @Override
    public void onEnable() {
        saveDefaultConfig();

        opKey = new NamespacedKey(this, "infinity_is_op");
        maceKey = new NamespacedKey(this, "infinity_is_god_mace");
        killCountKey = new NamespacedKey(this, "infinity_kill_count");
        enchantSnapKey = new NamespacedKey(this, "infinity_op_ench_snap");
        customNameKey = new NamespacedKey(this, "infinity_op_custom_name");
        projectileBypassKey = new NamespacedKey(this, "proj_bypass_shield");
        projectileGlowKey = new NamespacedKey(this, "proj_glowing");
        godMaceModelKey = new NamespacedKey("infinityweapons", "god_mace");
        spearSpeedKey = new NamespacedKey(this, "op_spear_attack_speed");
        opSwordHealthKey = new NamespacedKey(this, "op_sword_inv_health");
        opAxeHealthKey = new NamespacedKey(this, "op_axe_kill_health");

        loadSeasonData();
        getServer().getPluginManager().registerEvents(this, this);
        registerCommands();
        registerCustomRecipes();
        startGlobalTickingTasks();
        getLogger().info("InfinityWeapons v3.0.0 (Season 2 - Paper 26.2) enabled!");
    }

    @Override
    public void onDisable() {
        saveSeasonData();
        if (godMaceBossBar != null) {
            godMaceBossBar.removeAll();
            godMaceBossBar = null;
        }
        for (TrackedBossBar tbb : craftedBossBars) {
            tbb.bar.removeAll();
        }
        craftedBossBars.clear();
        activeBleeds.clear();
        clampZones.clear();
    }

    private void registerCommands() {
        for (String cmdName : List.of("windburst", "opfishingrod", "stabshot", "nuke", "wither", "dog", "iw")) {
            var cmd = getCommand(cmdName);
            if (cmd != null) {
                cmd.setExecutor(this);
                cmd.setTabCompleter(this);
            }
        }
    }

    // --- DATA PERSISTENCE ---

    private void loadSeasonData() {
        dataFile = new File(getDataFolder(), "data.yml");
        if (!dataFile.exists()) {
            dataConfig = new YamlConfiguration();
            return;
        }
        dataConfig = YamlConfiguration.loadConfiguration(dataFile);
        activeOpCounts.clear();
        ConfigurationSection countsSec = dataConfig.getConfigurationSection("active-counts");
        if (countsSec != null) {
            for (String key : countsSec.getKeys(false)) {
                activeOpCounts.put(key, countsSec.getInt(key, 0));
            }
        }
        craftedOnceTypes.clear();
        craftedOnceTypes.addAll(dataConfig.getStringList("crafted-locked"));

        seasonStats.clear();
        ConfigurationSection statsSec = dataConfig.getConfigurationSection("stats");
        if (statsSec != null) {
            for (String uuidStr : statsSec.getKeys(false)) {
                try {
                    UUID uuid = UUID.fromString(uuidStr);
                    String name = statsSec.getString(uuidStr + ".name", "Unknown");
                    int kills = statsSec.getInt(uuidStr + ".kills", 0);
                    int strips = statsSec.getInt(uuidStr + ".strips", 0);
                    seasonStats.put(uuid, new PlayerStats(name, kills, strips));
                } catch (IllegalArgumentException ignored) {
                }
            }
        }
    }

    private void saveSeasonData() {
        if (dataFile == null) return;
        dataConfig = new YamlConfiguration();
        for (Map.Entry<String, Integer> e : activeOpCounts.entrySet()) {
            dataConfig.set("active-counts." + e.getKey(), Math.max(0, e.getValue()));
        }
        dataConfig.set("crafted-locked", new ArrayList<>(craftedOnceTypes));
        for (Map.Entry<UUID, PlayerStats> e : seasonStats.entrySet()) {
            String path = "stats." + e.getKey();
            dataConfig.set(path + ".name", e.getValue().name);
            dataConfig.set(path + ".kills", e.getValue().opKills);
            dataConfig.set(path + ".strips", e.getValue().opStrips);
        }
        try {
            if (!getDataFolder().exists()) getDataFolder().mkdirs();
            dataConfig.save(dataFile);
        } catch (IOException ex) {
            getLogger().warning("Failed to save data.yml: " + ex.getMessage());
        }
    }

    // --- RECIPES ---

    private void registerCustomRecipes() {
        NamespacedKey netheriteKey = new NamespacedKey(this, "custom_netherite_ingot_craft");
        if (Bukkit.getRecipe(netheriteKey) == null) {
            ShapelessRecipe recipe = new ShapelessRecipe(netheriteKey, new ItemStack(Material.NETHERITE_INGOT));
            recipe.addIngredient(Material.GOLD_INGOT);
            recipe.addIngredient(2, Material.NETHERITE_SCRAP);
            addAndTrackRecipe(netheriteKey, recipe);
        }

        NamespacedKey appleKey = new NamespacedKey(this, "custom_golden_apple");
        if (Bukkit.getRecipe(appleKey) == null) {
            ShapelessRecipe recipe = new ShapelessRecipe(appleKey, new ItemStack(Material.GOLDEN_APPLE));
            recipe.addIngredient(Material.APPLE);
            recipe.addIngredient(4, Material.GOLD_INGOT);
            addAndTrackRecipe(appleKey, recipe);
        }
    }

    private void addAndTrackRecipe(NamespacedKey key, Recipe recipe) {
        Bukkit.addRecipe(recipe);
        registeredRecipeKeys.add(key);
    }

    @EventHandler
    public void onPlayerJoin(PlayerJoinEvent event) {
        Player player = event.getPlayer();
        for (NamespacedKey key : registeredRecipeKeys) {
            player.discoverRecipe(key);
        }
        if (godMaceBossBar != null) {
            godMaceBossBar.addPlayer(player);
        }
        for (TrackedBossBar tbb : craftedBossBars) {
            tbb.bar.addPlayer(player);
        }
        applyBountyTabName(player);
    }

    // Season 2 OP Weapon Recipe:
    // Row 1: Nether Star   | Any Player Head | Nether Star
    // Row 2: Netherite Blk | Weapon / Tool   | Netherite Blk
    // Row 3: Diamond Block | Diamond Block   | Diamond Block
    // Locked after 1 craft per weapon type (must unlock extra copies via kills!).
    @EventHandler(priority = EventPriority.HIGHEST)
    public void onPrepareItemCraft(PrepareItemCraftEvent event) {
        CraftingInventory inv = event.getInventory();
        ItemStack[] matrix = inv.getMatrix();
        if (matrix.length != 9) return;

        if (isOpWeaponPattern(matrix)) {
            if (isGraceActive()) {
                inv.setResult(null);
                return;
            }
            ItemStack center = matrix[4].clone();
            center.setAmount(1);
            String typeKey = getWeaponCategoryKey(center.getType());
            if (craftedOnceTypes.contains(typeKey)) {
                inv.setResult(null);
                return;
            }
            if (typeKey.equals("mace") && activeOpCounts.getOrDefault("mace", 0) >= 1) {
                inv.setResult(null);
                return;
            }
            makeWeaponOP(center, typeKey.equals("mace"));
            inv.setResult(center);
            return;
        }

        // Smithing Template duplication (ALL armor trims + Netherite Upgrade): 1 template + 2 diamonds + 6 filler items -> 2 templates
        ItemStack templateStack = null;
        int templateCount = 0;
        int diamondCount = 0;
        int otherNonEmpty = 0;
        for (ItemStack s : matrix) {
            if (s == null || s.getType().isAir()) continue;
            Material m = s.getType();
            if (m.name().endsWith("_SMITHING_TEMPLATE")) {
                templateCount++;
                templateStack = s;
            } else if (m == Material.DIAMOND) {
                diamondCount++;
            } else {
                otherNonEmpty++;
            }
        }
        if (templateCount == 1 && diamondCount == 2 && otherNonEmpty == 6 && templateStack != null) {
            ItemStack result = templateStack.clone();
            result.setAmount(2);
            inv.setResult(result);
        }
    }

    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onCraftItem(CraftItemEvent event) {
        ItemStack result = event.getCurrentItem();
        if (result == null || !isOP(result)) return;
        if (!(event.getWhoClicked() instanceof Player player)) return;

        if (isGraceActive()) {
            event.setCancelled(true);
            player.sendMessage("§c[InfinityWeapons] §7OP crafting is disabled during grace period!");
            return;
        }

        String typeKey = getWeaponCategoryKey(result.getType());
        if (craftedOnceTypes.contains(typeKey) || (typeKey.equals("mace") && activeOpCounts.getOrDefault("mace", 0) >= 1)) {
            event.setCancelled(true);
            player.sendMessage("§c[InfinityWeapons] §7This weapon has already been crafted! Unlock more via kills.");
            return;
        }

        craftedOnceTypes.add(typeKey);
        activeOpCounts.put(typeKey, activeOpCounts.getOrDefault(typeKey, 0) + 1);
        saveSeasonData();

        Location loc = player.getLocation();
        if (typeKey.equals("mace")) {
            startGodMaceBossBar(loc);
            broadcast("§6§l[GOD MACE] §e" + player.getName()
                    + " §7crafted the §c§lGOD MACE §7at §fX: " + loc.getBlockX()
                    + " Y: " + loc.getBlockY() + " Z: " + loc.getBlockZ() + "§7!");
        } else {
            startCraftedOpBossBar(result.getType().name().replace("_", " "), loc);
            broadcast("§a§l[INFINITY WEAPONS] §e" + player.getName()
                    + " §7crafted an OP §e" + result.getType().name().replace("_", " ")
                    + " §7at §fX: " + loc.getBlockX() + " Y: " + loc.getBlockY() + " Z: " + loc.getBlockZ() + "§7!");
        }
    }

    private boolean isOpWeaponPattern(ItemStack[] m) {
        for (ItemStack s : m) {
            if (s == null || s.getType().isAir()) return false;
        }
        return m[0].getType() == Material.NETHER_STAR
                && m[1].getType() == Material.PLAYER_HEAD
                && m[2].getType() == Material.NETHER_STAR
                && m[3].getType() == Material.NETHERITE_BLOCK
                && isWeapon(m[4])
                && m[5].getType() == Material.NETHERITE_BLOCK
                && m[6].getType() == Material.DIAMOND_BLOCK
                && m[7].getType() == Material.DIAMOND_BLOCK
                && m[8].getType() == Material.DIAMOND_BLOCK;
    }

    // Preserve styled OP name (including custom rename -> UPPERCASE BOLD GREEN non-italic) in anvils
    @EventHandler(priority = EventPriority.HIGHEST)
    public void onPrepareAnvil(PrepareAnvilEvent event) {
        ItemStack result = event.getResult();
        if (result == null || result.getType().isAir()) return;
        if (isOP(result)) {
            restoreOpStyledName(result);
            event.setResult(result);
        }
    }

    private Component buildOpDisplayName(ItemStack stack, boolean isGodMace) {
        if (isGodMace) {
            return Component.text("GOD MACE", NamedTextColor.RED, TextDecoration.BOLD)
                    .decoration(TextDecoration.ITALIC, false);
        }
        String savedCustom = getStringData(stack, customNameKey);
        if (!savedCustom.isEmpty()) {
            return Component.text(savedCustom.toUpperCase(Locale.ROOT), NamedTextColor.GREEN, TextDecoration.BOLD)
                    .decoration(TextDecoration.ITALIC, false);
        }
        String prettyName = stack.getType().name().replace("_", " ");
        return Component.text(prettyName + " OP", NamedTextColor.GREEN, TextDecoration.BOLD)
                .decoration(TextDecoration.ITALIC, false);
    }

    private void restoreOpStyledName(ItemStack stack) {
        ItemMeta meta = stack.getItemMeta();
        if (meta == null) return;
        boolean godMace = hasGodMace(stack);
        Component expected = buildOpDisplayName(stack, godMace);
        Component current = meta.displayName();
        boolean changed = false;
        if (current == null || !current.equals(expected)) {
            meta.displayName(expected);
            changed = true;
        }
        if (godMace && !godMaceModelKey.equals(meta.getItemModel())) {
            meta.setItemModel(godMaceModelKey);
            changed = true;
        }
        if (changed) {
            stack.setItemMeta(meta);
        }
    }

    // --- GLOBAL TICK LOOP ---

    private void startGlobalTickingTasks() {
        new BukkitRunnable() {
            private long tickCounter = 0;

            @Override
            public void run() {
                tickCounter++;

                // 0. God Mace 10-min BossBar
                if (godMaceBossBar != null) {
                    godMaceBossTicksRemaining--;
                    if (godMaceBossTicksRemaining <= 0) {
                        godMaceBossBar.removeAll();
                        godMaceBossBar = null;
                        godMaceObtainLoc = null;
                        godMaceBossTicksRemaining = 0;
                    } else if (tickCounter % 20 == 0) {
                        updateGodMaceBossBar();
                    }
                }

                // 0b. Crafted OP weapon short BossBars
                Iterator<TrackedBossBar> cbIt = craftedBossBars.iterator();
                while (cbIt.hasNext()) {
                    TrackedBossBar tbb = cbIt.next();
                    tbb.remainingTicks--;
                    if (tbb.remainingTicks <= 0) {
                        tbb.bar.removeAll();
                        cbIt.remove();
                    } else if (tickCounter % 20 == 0) {
                        double p = Math.max(0.0, Math.min(1.0, (double) tbb.remainingTicks / tbb.totalTicks));
                        tbb.bar.setProgress(p);
                        for (Player online : Bukkit.getOnlinePlayers()) {
                            if (!tbb.bar.getPlayers().contains(online)) {
                                tbb.bar.addPlayer(online);
                            }
                        }
                    }
                }

                // 1. Velocity clamp zones (prevents flying 6000 blocks high from Nuke/Stab)
                Iterator<VelocityClampZone> zoneIt = clampZones.iterator();
                while (zoneIt.hasNext()) {
                    VelocityClampZone zone = zoneIt.next();
                    zone.ticksRemaining--;
                    World world = Bukkit.getWorld(zone.worldId);
                    if (world != null) {
                        for (Entity e : world.getNearbyEntities(zone.center, zone.radius, world.getMaxHeight(), zone.radius)) {
                            if (e instanceof LivingEntity living) {
                                clampEntityVelocity(living);
                            }
                        }
                    }
                    if (zone.ticksRemaining <= 0) {
                        zoneIt.remove();
                    }
                }

                // 2. Protect dropped God Mace entities + red beacon particles
                if (tickCounter % 10 == 0 && !godMaceEntities.isEmpty()) {
                    Iterator<UUID> gmIt = godMaceEntities.iterator();
                    while (gmIt.hasNext()) {
                        UUID entityId = gmIt.next();
                        Entity e = Bukkit.getEntity(entityId);
                        if (!(e instanceof Item itemEntity) || !itemEntity.isValid()) {
                            gmIt.remove();
                            continue;
                        }
                        itemEntity.setInvulnerable(true);
                        itemEntity.setUnlimitedLifetime(true);
                        World world = itemEntity.getWorld();
                        Location loc = itemEntity.getLocation();

                        // Red particle beacon + ring so players can spot it easily
                        Particle.DustOptions redDust = new Particle.DustOptions(Color.RED, 1.8f);
                        for (double h = 0.2; h <= 8.0; h += 0.9) {
                            world.spawnParticle(Particle.DUST, loc.getX(), loc.getY() + h, loc.getZ(), 1, 0.08, 0.05, 0.08, 0.0, redDust);
                        }
                        for (int k = 0; k < 8; k++) {
                            double angle = (Math.PI * 2.0 * k) / 8.0 + (tickCounter * 0.15);
                            world.spawnParticle(Particle.DUST,
                                    loc.getX() + Math.cos(angle) * 0.85,
                                    loc.getY() + 0.35,
                                    loc.getZ() + Math.sin(angle) * 0.85,
                                    1, 0.0, 0.0, 0.0, 0.0, redDust);
                        }

                        if (loc.getY() < world.getMinHeight() + 1) {
                            int safeX = loc.getBlockX();
                            int safeZ = loc.getBlockZ();
                            int safeY = world.getHighestBlockYAt(safeX, safeZ) + 2;
                            itemEntity.teleport(new Location(world, safeX + 0.5, safeY, safeZ + 0.5));
                            itemEntity.setVelocity(new Vector(0, 0, 0));
                            broadcast("§c§l[GOD MACE] §7The God Mace escaped the void! Safe at §fX: " + safeX + " Y: " + safeY + " Z: " + safeZ);
                        }
                    }
                }

                // 3. Player ticks
                for (Player player : Bukkit.getOnlinePlayers()) {
                    ItemStack mainHand = player.getInventory().getItemInMainHand();
                    Material currentType = mainHand.getType();

                    if (isOP(mainHand) && currentType.name().contains("SPEAR")) {
                        player.setCooldown(currentType, 0);
                    }

                    if (tickCounter % 10 == 0) {
                        updateOpEnchantmentsForInventory(player.getInventory());
                        updatePlayerHealthBonuses(player);

                        if (isWeapon(mainHand) && !isOP(mainHand)) {
                            sendKillProgressOverlay(player, mainHand);
                        }
                    }

                    if (tickCounter % 20 == 0) {
                        UUID uuid = player.getUniqueId();
                        Material lastType = playerLastWeapon.get(uuid);

                        if (lastType != null && lastType != currentType && isAxe(lastType)) {
                            UUID lastTarget = attackerLastTarget.remove(uuid);
                            if (lastTarget != null && targetProtectionShredPercent.remove(lastTarget) != null) {
                                player.sendMessage("§c§l[AXE] §7Switched weapon: armor shred stack reset!");
                            }
                        }
                        playerLastWeapon.put(uuid, currentType);

                        if (isOP(mainHand) && (currentType.name().endsWith("_PICKAXE") || currentType.name().endsWith("_SHOVEL"))) {
                            player.addPotionEffect(new PotionEffect(PotionEffectType.HASTE, 60, 6, true, false, true));
                        }
                    }
                }

                // 4. Axe bleed (0.5 heart every 5s for 1 minute)
                Iterator<Map.Entry<UUID, BleedState>> it = activeBleeds.entrySet().iterator();
                while (it.hasNext()) {
                    Map.Entry<UUID, BleedState> entry = it.next();
                    UUID victimId = entry.getKey();
                    Entity e = Bukkit.getEntity(victimId);
                    if (!(e instanceof LivingEntity victim) || !victim.isValid() || victim.isDead()) {
                        it.remove();
                        continue;
                    }

                    BleedState state = entry.getValue();
                    state.ticksUntilNextHit--;
                    if (state.ticksUntilNextHit <= 0) {
                        state.ticksUntilNextHit = 100;
                        state.remainingTicks--;

                        double nextHealth = victim.getHealth() - 1.0;
                        if (nextHealth <= 0.0) {
                            Player attacker = Bukkit.getPlayer(state.attackerId);
                            if (attacker != null) {
                                victim.damage(1.0, attacker);
                            } else {
                                victim.damage(1.0);
                            }
                        } else {
                            victim.setHealth(nextHealth);
                            victim.getWorld().playSound(victim.getLocation(), Sound.ENTITY_PLAYER_HURT, 0.5f, 1.2f);
                        }

                        if (state.remainingTicks <= 0) {
                            it.remove();
                        }
                    }
                }
            }
        }.runTaskTimer(this, 0L, 1L);
    }

    private void clampEntityVelocity(LivingEntity entity) {
        Vector vel = entity.getVelocity();
        double vx = Math.max(-MAX_LAUNCH_VH, Math.min(MAX_LAUNCH_VH, vel.getX()));
        double vy = Math.min(MAX_LAUNCH_VY, vel.getY());
        double vz = Math.max(-MAX_LAUNCH_VH, Math.min(MAX_LAUNCH_VH, vel.getZ()));
        if (vx != vel.getX() || vy != vel.getY() || vz != vel.getZ()) {
            entity.setVelocity(new Vector(vx, vy, vz));
        }
    }

    private void updatePlayerHealthBonuses(Player player) {
        AttributeInstance maxHealthAttr = player.getAttribute(Attribute.MAX_HEALTH);
        if (maxHealthAttr == null) return;

        // 1. OP Sword: +5 hearts (+10 HP) while anywhere in inventory
        boolean hasOpSword = false;
        for (ItemStack s : player.getInventory().getContents()) {
            if (isOP(s) && s.getType().name().endsWith("_SWORD")) {
                hasOpSword = true;
                break;
            }
        }
        setOrRemoveModifier(maxHealthAttr, opSwordHealthKey, hasOpSword ? 10.0 : 0.0);

        // 2. OP Axe: +1 heart (+2 HP) per kill, capped at 20 hearts total (40 HP)
        double axeBonus = Math.min(MAX_AXE_BONUS_HEALTH, playerAxeBonusHealth.getOrDefault(player.getUniqueId(), 0.0));
        setOrRemoveModifier(maxHealthAttr, opAxeHealthKey, axeBonus);

        if (player.getHealth() > maxHealthAttr.getValue()) {
            player.setHealth(maxHealthAttr.getValue());
        }
    }

    private void setOrRemoveModifier(AttributeInstance attr, NamespacedKey key, double amount) {
        for (AttributeModifier mod : new ArrayList<>(attr.getModifiers())) {
            if (mod.getKey().equals(key)) {
                if (Math.abs(mod.getAmount() - amount) < 0.001 && amount > 0.0) {
                    return;
                }
                attr.removeModifier(mod);
            }
        }
        if (amount > 0.0) {
            attr.addModifier(new AttributeModifier(key, amount, AttributeModifier.Operation.ADD_NUMBER, EquipmentSlotGroup.ANY));
        }
    }

    // OP Sword buff: Golden Apple gives 4 absorption hearts (8 HP), Notch Apple gives 10 absorption hearts (20 HP)
    @EventHandler(priority = EventPriority.MONITOR, ignoreCancelled = true)
    public void onPlayerConsume(PlayerItemConsumeEvent event) {
        Material mat = event.getItem().getType();
        if (mat != Material.GOLDEN_APPLE && mat != Material.ENCHANTED_GOLDEN_APPLE) return;
        Player player = event.getPlayer();
        boolean hasOpSword = false;
        for (ItemStack s : player.getInventory().getContents()) {
            if (isOP(s) && s.getType().name().endsWith("_SWORD")) {
                hasOpSword = true;
                break;
            }
        }
        if (!hasOpSword) return;

        // Run 1 tick after vanilla applies the apple's absorption
        double targetAbsorption = (mat == Material.ENCHANTED_GOLDEN_APPLE) ? 20.0 : 8.0; // 10 hearts vs 4 hearts
        Bukkit.getScheduler().runTaskLater(this, () -> {
            if (!player.isOnline()) return;
            if (player.getAbsorptionAmount() < targetAbsorption) {
                player.setAbsorptionAmount(targetAbsorption);
            }
        }, 1L);
    }

    private void sendKillProgressOverlay(Player player, ItemStack weapon) {
        int currentKills = getIntData(weapon, killCountKey);
        String typeKey = getWeaponCategoryKey(weapon.getType());
        int reqKills = getRequiredKills(typeKey);
        int remKills = Math.max(0, reqKills - currentKills);

        if (typeKey.equals("mace") && activeOpCounts.getOrDefault("mace", 0) >= 1) {
            player.sendActionBar(Component.text("§c⚔ GOD MACE: §7Already unlocked (1/1 max)"));
            return;
        }
        player.sendActionBar(Component.text(
                "§e⚔ OP: §f" + currentKills + "/" + reqKills + " kills §7(§e" + remKills + " left§7)"
        ));
    }

    private int getRequiredKills(String typeKey) {
        int base = getConfig().getInt("kill-requirements." + typeKey + ".base", 10);
        int step = getConfig().getInt("kill-requirements." + typeKey + ".step", 5);
        int active = activeOpCounts.getOrDefault(typeKey, 0);
        return Math.max(1, base + (active * step));
    }

    private String getWeaponCategoryKey(Material mat) {
        String n = mat.name();
        if (mat == Material.MACE) return "mace";
        if (mat == Material.FISHING_ROD) return "fishing_rod";
        if (n.endsWith("_SWORD")) return "sword";
        if (n.endsWith("_AXE")) return "axe";
        if (mat == Material.TRIDENT) return "trident";
        if (mat == Material.BOW) return "bow";
        if (mat == Material.CROSSBOW) return "crossbow";
        if (n.contains("SPEAR")) return "spear";
        if (n.endsWith("_PICKAXE")) return "pickaxe";
        if (n.endsWith("_SHOVEL")) return "shovel";
        return "sword";
    }

    // --- BOSSBARS ---

    private void startGodMaceBossBar(Location obtainLoc) {
        if (godMaceBossBar != null) {
            godMaceBossBar.removeAll();
        }
        godMaceObtainLoc = obtainLoc.clone();
        int seconds = Math.max(10, getConfig().getInt("bossbar.god-mace-seconds", 600));
        godMaceBossTicksRemaining = seconds * 20;
        godMaceBossBar = Bukkit.createBossBar(formatGodMaceBossBarTitle(), BarColor.RED, BarStyle.SOLID);
        godMaceBossBar.setProgress(1.0);
        for (Player player : Bukkit.getOnlinePlayers()) {
            godMaceBossBar.addPlayer(player);
        }
    }

    private void updateGodMaceBossBar() {
        if (godMaceBossBar == null || godMaceObtainLoc == null) return;
        int totalTicks = Math.max(20, getConfig().getInt("bossbar.god-mace-seconds", 600) * 20);
        double progress = Math.max(0.0, Math.min(1.0, (double) godMaceBossTicksRemaining / totalTicks));
        godMaceBossBar.setProgress(progress);
        godMaceBossBar.setTitle(formatGodMaceBossBarTitle());

        for (Player player : Bukkit.getOnlinePlayers()) {
            if (!godMaceBossBar.getPlayers().contains(player)) {
                godMaceBossBar.addPlayer(player);
            }
        }
    }

    private String formatGodMaceBossBarTitle() {
        int totalSeconds = Math.max(0, (godMaceBossTicksRemaining + 19) / 20);
        int mins = totalSeconds / 60;
        int secs = totalSeconds % 60;
        return "§c§lGOD MACE §7| Obtained at §fX: " + godMaceObtainLoc.getBlockX()
                + " Y: " + godMaceObtainLoc.getBlockY() + " Z: " + godMaceObtainLoc.getBlockZ()
                + " §7| §e" + String.format("%02d:%02d", mins, secs);
    }

    private void startCraftedOpBossBar(String weaponLabel, Location loc) {
        int seconds = Math.max(10, getConfig().getInt("bossbar.crafted-op-seconds", 90));
        int ticks = seconds * 20;
        String title = "§a§lOP " + weaponLabel + " §7| Crafted at §fX: " + loc.getBlockX()
                + " Y: " + loc.getBlockY() + " Z: " + loc.getBlockZ();
        BossBar bar = Bukkit.createBossBar(title, BarColor.GREEN, BarStyle.SOLID);
        bar.setProgress(1.0);
        for (Player online : Bukkit.getOnlinePlayers()) {
            bar.addPlayer(online);
        }
        craftedBossBars.add(new TrackedBossBar(bar, ticks));
    }

    // --- GOD MACE ENDER CHEST BLOCK + PROTECTION ---

    @EventHandler(priority = EventPriority.HIGH, ignoreCancelled = true)
    public void onInventoryClick(InventoryClickEvent event) {
        if (event.getView().getTopInventory().getType() != InventoryType.ENDER_CHEST) return;
        ItemStack current = event.getCurrentItem();
        ItemStack cursor = event.getCursor();
        boolean topClick = event.getClickedInventory() != null && event.getClickedInventory().getType() == InventoryType.ENDER_CHEST;

        if ((topClick && hasGodMace(cursor)) || (!topClick && event.isShiftClick() && hasGodMace(current))) {
            event.setCancelled(true);
            if (event.getWhoClicked() instanceof Player p) {
                p.sendMessage("§c§l[GOD MACE] §7You cannot store the God Mace in an Ender Chest!");
            }
        }
    }

    @EventHandler(priority = EventPriority.HIGH, ignoreCancelled = true)
    public void onInventoryDrag(InventoryDragEvent event) {
        if (event.getView().getTopInventory().getType() != InventoryType.ENDER_CHEST) return;
        if (!hasGodMace(event.getOldCursor())) return;
        for (int slot : event.getRawSlots()) {
            if (slot < event.getView().getTopInventory().getSize()) {
                event.setCancelled(true);
                if (event.getWhoClicked() instanceof Player p) {
                    p.sendMessage("§c§l[GOD MACE] §7You cannot store the God Mace in an Ender Chest!");
                }
                return;
            }
        }
    }

    @EventHandler
    public void onPlayerDropItem(PlayerDropItemEvent event) {
        Item itemEntity = event.getItemDrop();
        if (hasGodMace(itemEntity.getItemStack())) {
            itemEntity.setInvulnerable(true);
            itemEntity.setUnlimitedLifetime(true);
            godMaceEntities.add(itemEntity.getUniqueId());
        }
    }

    @EventHandler
    public void onEntityDropItem(EntityDropItemEvent event) {
        Item itemEntity = event.getItemDrop();
        if (hasGodMace(itemEntity.getItemStack())) {
            itemEntity.setInvulnerable(true);
            itemEntity.setUnlimitedLifetime(true);
            godMaceEntities.add(itemEntity.getUniqueId());
        }
    }

    @EventHandler
    public void onItemDespawn(ItemDespawnEvent event) {
        if (hasGodMace(event.getEntity().getItemStack())) {
            event.setCancelled(true);
        }
    }

    @EventHandler
    public void onItemDamage(EntityDamageEvent event) {
        if (event.getEntity() instanceof Item itemEntity && hasGodMace(itemEntity.getItemStack())) {
            event.setCancelled(true);
        }
    }

    // --- OP PICKAXE: AUTO-SMELT + FORTUNE 5 ---

    @EventHandler(priority = EventPriority.HIGHEST, ignoreCancelled = true)
    public void onBlockBreak(BlockBreakEvent event) {
        Player player = event.getPlayer();
        ItemStack tool = player.getInventory().getItemInMainHand();
        Block block = event.getBlock();
        Material blockType = block.getType();

        if (!isOP(tool) || !tool.getType().name().endsWith("_PICKAXE")) {
            return;
        }

        Material cookedDrop = switch (blockType) {
            case IRON_ORE, DEEPSLATE_IRON_ORE -> Material.IRON_INGOT;
            case GOLD_ORE, DEEPSLATE_GOLD_ORE, NETHER_GOLD_ORE -> Material.GOLD_INGOT;
            case COPPER_ORE, DEEPSLATE_COPPER_ORE -> Material.COPPER_INGOT;
            case ANCIENT_DEBRIS -> Material.NETHERITE_SCRAP;
            default -> null;
        };
        if (cookedDrop == null) return;

        event.setDropItems(false);
        int fortuneLevel = Math.max(5, tool.getEnchantmentLevel(Enchantment.FORTUNE));
        int amount = 1 + (int) (Math.random() * (fortuneLevel + 1));
        Location dropLoc = block.getLocation().add(0.5, 0.5, 0.5);
        block.getWorld().dropItemNaturally(dropLoc, new ItemStack(cookedDrop, amount));
        block.getWorld().playSound(dropLoc, Sound.BLOCK_FURNACE_FIRE_CRACKLE, 0.6f, 1.3f);
    }

    // --- OP FISHING ROD: STAB SHOT / NUKE / WITHER CANNON / DOG CANNON ---

    @EventHandler
    public void onPlayerInteract(PlayerInteractEvent event) {
        if (event.getAction() != Action.RIGHT_CLICK_AIR && event.getAction() != Action.RIGHT_CLICK_BLOCK) {
            return;
        }
        Player player = event.getPlayer();
        ItemStack stack = event.getItem();
        if (stack == null || stack.getType().isAir()) return;

        if (isOP(stack) && stack.getType().name().contains("SPEAR")) {
            player.setCooldown(stack.getType(), 0);
            return;
        }
        if (!isOP(stack) || stack.getType() != Material.FISHING_ROD) {
            return;
        }

        UUID uuid = player.getUniqueId();
        RodMode mode = playerRodModes.getOrDefault(uuid, RodMode.STAB_SHOT);
        long modeCooldownTicks = Math.max(0L, getConfig().getLong("rod-cooldowns-ticks." + mode.key, 1200L));
        long modeCooldownMs = modeCooldownTicks * 50L;

        Map<RodMode, Long> modeMap = rodCooldowns.computeIfAbsent(uuid, k -> new EnumMap<>(RodMode.class));
        long now = System.currentTimeMillis();
        long lastUse = modeMap.getOrDefault(mode, 0L);
        long remainingMs = modeCooldownMs - (now - lastUse);

        if (remainingMs > 0) {
            long secondsLeft = (remainingMs + 999) / 1000;
            player.sendMessage("§c§l[OP ROD] §e" + mode.displayName + " §7cooldown: §e" + secondsLeft + "s §7remaining.");
            return;
        }

        World world = player.getWorld();
        RayTraceResult ray = world.rayTrace(
                player.getEyeLocation(),
                player.getEyeLocation().getDirection(),
                ROD_MAX_RANGE,
                FluidCollisionMode.NEVER,
                true,
                0.5,
                e -> !e.equals(player) && e instanceof LivingEntity
        );

        if (ray == null || ray.getHitPosition() == null) {
            player.sendMessage("§c§l[OP ROD] §7No target or block within 500 blocks!");
            return;
        }

        Location targetLoc = ray.getHitPosition().toLocation(world);
        modeMap.put(mode, now);

        int delayTicks = Math.max(1, getConfig().getInt("rod-impact-delay-ticks", 20));
        if (mode == RodMode.NUKE) {
            spawnConcentricNukeRings(world, player, targetLoc);
        } else if (mode == RodMode.WITHER) {
            executeWitherCannon(world, player, targetLoc);
        } else {
            world.playSound(targetLoc, Sound.ENTITY_TNT_PRIMED, 1.0f, 1.2f);
            Bukkit.getScheduler().runTaskLater(this, () -> executeRodStrike(world, player, targetLoc, mode), delayTicks);
        }

        world.playSound(player.getLocation(), Sound.ENTITY_EXPERIENCE_ORB_PICKUP, 0.8f, 0.8f);
        int triggered = triggerPlayerStasisChambers(player, world);
        String delayLabel = (mode == RodMode.NUKE || mode == RodMode.WITHER) ? "launching from +26 blocks" : "impact in 1s";
        player.sendMessage("§c§l[OP ROD] §e" + mode.displayName + " §7locked at §fX: "
                + targetLoc.getBlockX() + " Y: " + targetLoc.getBlockY() + " Z: " + targetLoc.getBlockZ()
                + " §7(" + delayLabel + ")"
                + (triggered == 0 ? "" : " §7| §e" + triggered + " §7stasis chamber(s)"));
    }

    private void executeRodStrike(World world, Player owner, Location targetLoc, RodMode mode) {
        switch (mode) {
            case STAB_SHOT -> executeStabShot(world, owner, targetLoc);
            case NUKE -> spawnConcentricNukeRings(world, owner, targetLoc);
            case WITHER -> executeWitherCannon(world, owner, targetLoc);
            case DOG -> executeDogCannon(world, owner, targetLoc);
        }
    }

    private void executeStabShot(World world, Player owner, Location targetLoc) {
        int blockX = targetLoc.getBlockX();
        int blockZ = targetLoc.getBlockZ();
        double baseX = blockX + 0.5;
        double baseZ = blockZ + 0.5;

        int surfaceY = world.getHighestBlockYAt(blockX, blockZ);
        int minY = world.getMinHeight() + 1;
        int topY = surfaceY + 1;

        // 1. Find the exact stopY FIRST so mobs under water / obsidian DON'T die when there is no blast!
        int stopY = minY - 1;
        for (int y = topY; y >= minY; y--) {
            if (isStabShotStopBlock(world.getBlockAt(blockX, y, blockZ))) {
                stopY = y + 1;
                break;
            }
        }
        if (stopY < minY) stopY = minY;
        if (stopY > topY) {
            // Hit water or unbreakable block immediately at the surface -> ZERO damage, ZERO crater!
            return;
        }

        // 2. Apply ONE calibrated core blast hit ONLY between stopY and topY (so water protects mobs below!)
        Location coreCenter = new Location(world, baseX, (topY + stopY) * 0.5, baseZ);
        double halfHeight = Math.max(2.0, (topY - stopY) * 0.5 + 2.0);
        for (Entity entity : world.getNearbyEntities(coreCenter, 6.0, halfHeight, 6.0)) {
            if (!(entity instanceof LivingEntity living) || living.isDead()) continue;
            double ey = living.getLocation().getY();
            if (ey < stopY - 1.0 || ey > topY + 6.0) continue;
            double dx = living.getLocation().getX() - baseX;
            double dz = living.getLocation().getZ() - baseZ;
            double horizDist = Math.sqrt(dx * dx + dz * dz);
            if (horizDist <= 5.0) {
                double factor = Math.max(0.4, 1.0 - (horizDist / 6.0));
                double stabDamage = 58.0 * factor;
                if (owner != null && owner.isOnline()) {
                    living.damage(stabDamage, owner);
                } else {
                    living.damage(stabDamage);
                }
            }
        }

        // 3. Direct jagged shaft carving down to stopY with physics updates on the outer edge (no floating water!)
        int totalDepth = Math.max(1, surfaceY - minY);
        for (int y = topY; y >= stopY; y--) {
            double depthRatio = (double) Math.max(0, surfaceY - y) / totalDepth;
            double baseRadius = 5.2 - depthRatio * 2.2;
            int maxR = (int) Math.ceil(baseRadius + 1.5);

            for (int dx = -maxR; dx <= maxR; dx++) {
                for (int dz = -maxR; dz <= maxR; dz++) {
                    double dist = Math.sqrt(dx * dx + dz * dz);
                    double angle = Math.atan2(dz, dx);
                    double wallNoise = Math.sin(angle * 5.0 + y * 0.45) * 0.65
                            + Math.cos(angle * 3.0 - y * 0.35) * 0.55
                            + (Math.random() - 0.5) * 0.7;
                    if (dist <= baseRadius + wallNoise) {
                        Block b = world.getBlockAt(blockX + dx, y, blockZ + dz);
                        if (!isStabShotStopBlock(b) && !b.getType().isAir()) {
                            boolean isEdge = dist >= (baseRadius + wallNoise - 1.5);
                            b.setType(Material.AIR, isEdge);
                        }
                    }
                }
            }

            if (y == surfaceY || (surfaceY - y) % 8 == 0) {
                Location pLoc = new Location(world, baseX, y + 0.5, baseZ);
                world.spawnParticle(Particle.EXPLOSION_EMITTER, pLoc, 2, 1.5, 0.5, 1.5, 0.0);
                world.spawnParticle(Particle.LARGE_SMOKE, pLoc, 12, 2.0, 0.6, 2.0, 0.02);
            }
        }

        Location surfaceLoc = new Location(world, baseX, surfaceY + 0.5, baseZ);
        world.playSound(surfaceLoc, Sound.ENTITY_GENERIC_EXPLODE, 2.5f, 0.65f);
        world.spawnParticle(Particle.EXPLOSION_EMITTER, surfaceLoc, 5, 2.0, 0.8, 2.0, 0.0);
        clampZones.add(new VelocityClampZone(world.getUID(), surfaceLoc, 20.0, 12));
    }

    private boolean isStabShotStopBlock(Block block) {
        Material mat = block.getType();
        if (mat.isAir()) return false;
        if (mat == Material.WATER || mat == Material.KELP || mat == Material.KELP_PLANT
                || mat == Material.SEAGRASS || mat == Material.TALL_SEAGRASS || mat == Material.BUBBLE_COLUMN) {
            return true;
        }
        if (mat.getHardness() < 0.0f) return true;
        if (mat == Material.OBSIDIAN
                || mat == Material.CRYING_OBSIDIAN
                || mat == Material.RESPAWN_ANCHOR
                || mat == Material.NETHERITE_BLOCK
                || mat == Material.ANCIENT_DEBRIS
                || mat == Material.REINFORCED_DEEPSLATE
                || mat == Material.ENCHANTING_TABLE
                || mat == Material.ENDER_CHEST
                || mat == Material.ANVIL
                || mat == Material.CHIPPED_ANVIL
                || mat == Material.DAMAGED_ANVIL) {
            return true;
        }
        return mat.getBlastResistance() >= 100.0f;
    }

    private void spawnConcentricNukeRings(World world, Player owner, Location targetLoc) {
        int blockX = targetLoc.getBlockX();
        int blockZ = targetLoc.getBlockZ();
        double baseX = blockX + 0.5;
        double baseZ = blockZ + 0.5;

        int surfaceY = world.getHighestBlockYAt(blockX, blockZ);
        double spawnY = surfaceY + 26.0;
        int fuse = 80;

        spawnNukeTnt(world, owner, baseX, spawnY, baseZ, fuse);
        double[] radii = {2.8, 5.6, 8.4, 11.2, 14.0, 16.8, 19.6, 22.4, 25.2, 28.0};
        int[] counts   = {8,   16,  24,  32,   40,   48,   56,   64,   72,   80};

        for (int rIdx = 0; rIdx < radii.length; rIdx++) {
            double r = radii[rIdx];
            int count = counts[rIdx];
            for (int i = 0; i < count; i++) {
                double angle = (Math.PI * 2.0 * i) / count;
                spawnNukeTnt(world, owner, baseX + Math.cos(angle) * r, spawnY, baseZ + Math.sin(angle) * r, fuse);
            }
        }

        Location soundLoc = new Location(world, baseX, surfaceY, baseZ);
        world.playSound(soundLoc, Sound.ENTITY_TNT_PRIMED, 2.0f, 0.7f);
        clampZones.add(new VelocityClampZone(world.getUID(), soundLoc, 48.0, 105));
    }

    private void spawnNukeTnt(World world, Player owner, double x, double y, double z, int fuse) {
        world.spawn(new Location(world, x, y, z), TNTPrimed.class, tnt -> {
            tnt.setVelocity(new Vector(0.0, -0.05, 0.0));
            tnt.setFuseTicks(fuse);
            if (owner != null && owner.isOnline()) {
                tnt.setSource(owner);
            }
        });
    }

    // Wither Cannon: 5 progressive waves of BLUE (charged) Wither Skulls dropping from surfaceY + 26
    private void executeWitherCannon(World world, Player owner, Location targetLoc) {
        int blockX = targetLoc.getBlockX();
        int blockZ = targetLoc.getBlockZ();
        double baseX = blockX + 0.5;
        double baseZ = blockZ + 0.5;
        int surfaceY = world.getHighestBlockYAt(blockX, blockZ);
        double spawnY = surfaceY + 26.0;

        int waves = Math.max(1, getConfig().getInt("wither-cannon-waves", 5));
        for (int w = 0; w < waves; w++) {
            final int waveIdx = w;
            long delay = waveIdx * 16L; // 0.8s between each wave
            Bukkit.getScheduler().runTaskLater(this, () -> {
                double radius = 3.0 + waveIdx * 3.5;
                int count = 8 + waveIdx * 10; // Wave 1: 8, Wave 2: 18, Wave 3: 28, Wave 4: 38, Wave 5: 48 (140 blue skulls!)
                for (int i = 0; i < count; i++) {
                    double angle = (Math.PI * 2.0 * i) / count;
                    double sx = baseX + Math.cos(angle) * radius;
                    double sz = baseZ + Math.sin(angle) * radius;
                    Location loc = new Location(world, sx, spawnY, sz);
                    world.spawn(loc, WitherSkull.class, skull -> {
                        skull.setCharged(true); // Blue wither skull!
                        skull.setVelocity(new Vector(0.0, -1.65, 0.0));
                        skull.setDirection(new Vector(0.0, -1.0, 0.0));
                        if (owner != null && owner.isOnline()) {
                            skull.setShooter(owner);
                        }
                    });
                }
                world.playSound(new Location(world, baseX, surfaceY, baseZ), Sound.ENTITY_WITHER_SHOOT, 1.8f, 0.8f + waveIdx * 0.08f);
            }, delay);
        }

        clampZones.add(new VelocityClampZone(world.getUID(), new Location(world, baseX, surfaceY, baseZ), 36.0, waves * 20 + 40));
    }

    private void executeDogCannon(World world, Player owner, Location targetLoc) {
        double baseX = targetLoc.getX();
        double baseY = targetLoc.getY() + 0.5;
        double baseZ = targetLoc.getZ();
        int wolfCount = Math.max(1, getConfig().getInt("dog-cannon-wolves", 25));

        for (int i = 0; i < wolfCount; i++) {
            double ox = (Math.random() - 0.5) * 3.6;
            double oz = (Math.random() - 0.5) * 3.6;
            world.spawn(new Location(world, baseX + ox, baseY, baseZ + oz), Wolf.class, wolf -> {
                if (owner != null && owner.isOnline()) {
                    wolf.setOwner(owner);
                    wolf.setTamed(true);
                }
                if (wolf.getEquipment() != null) {
                    wolf.getEquipment().setItem(EquipmentSlot.BODY, new ItemStack(Material.WOLF_ARMOR));
                }
                wolf.addPotionEffect(new PotionEffect(PotionEffectType.STRENGTH, 1800, 1, false, true, true));
                wolf.addPotionEffect(new PotionEffect(PotionEffectType.SPEED, 9600, 0, false, true, true));
                wolf.addPotionEffect(new PotionEffect(PotionEffectType.FIRE_RESISTANCE, 9600, 0, false, true, true));
                wolf.addPotionEffect(new PotionEffect(PotionEffectType.INVISIBILITY, 9600, 0, false, true, true));
            });
        }

        world.playSound(targetLoc, Sound.ENTITY_SPLASH_POTION_BREAK, 1.2f, 1.0f);
        world.spawnParticle(Particle.EXPLOSION, baseX, baseY, baseZ, 12, 1.5, 0.8, 1.5, 0.05);
    }

    private int triggerPlayerStasisChambers(Player player, World world) {
        UUID uuid = player.getUniqueId();
        List<Location> locations = new ArrayList<>(playerStasisChambers.getOrDefault(uuid, List.of()));
        for (Entity e : world.getNearbyEntities(player.getLocation(), 128.0, 128.0, 128.0)) {
            if (e instanceof EnderPearl pearl && player.equals(pearl.getShooter())) {
                Location pLoc = pearl.getLocation();
                boolean already = locations.stream().anyMatch(l -> l.getWorld().equals(world) && l.distanceSquared(pLoc) < 4.0);
                if (!already) locations.add(pLoc);
            }
        }
        if (!locations.isEmpty()) playerStasisChambers.put(uuid, locations);
        for (Location loc : locations) {
            world.playSound(loc, Sound.BLOCK_PISTON_CONTRACT, 1.0f, 1.2f);
            world.playSound(loc, Sound.ENTITY_ENDER_PEARL_THROW, 1.0f, 0.9f);
        }
        return locations.size();
    }

    // --- COMBAT, BOW/CROSSBOW GLOWING, SHIELD BYPASS, BLEED, DEATH ---

    @EventHandler
    public void onEntityShootBow(EntityShootBowEvent event) {
        if (!(event.getEntity() instanceof Player)) return;
        ItemStack bow = event.getBow();
        if (bow != null && isOP(bow) && event.getProjectile() instanceof Projectile proj) {
            proj.getPersistentDataContainer().set(projectileBypassKey, PersistentDataType.BYTE, (byte) 1);
            if (bow.getType() == Material.BOW || bow.getType() == Material.CROSSBOW) {
                proj.getPersistentDataContainer().set(projectileGlowKey, PersistentDataType.BYTE, (byte) 1);
            }
        }
    }

    @EventHandler(priority = EventPriority.HIGH, ignoreCancelled = true)
    public void onEntityDamageByEntity(EntityDamageByEntityEvent event) {
        if (!(event.getEntity() instanceof LivingEntity victim)) return;

        Player attacker = null;
        boolean bypassProjectile = false;
        boolean glowingProjectile = false;

        if (event.getDamager() instanceof Projectile proj) {
            if (proj.getPersistentDataContainer().has(projectileBypassKey, PersistentDataType.BYTE)) {
                bypassProjectile = true;
            }
            if (proj.getPersistentDataContainer().has(projectileGlowKey, PersistentDataType.BYTE)) {
                glowingProjectile = true;
            }
            if (proj.getShooter() instanceof Player p) {
                attacker = p;
            }
        } else if (event.getDamager() instanceof Player p) {
            attacker = p;
        }

        if (attacker == null || attacker.equals(victim)) return;

        // Track 30s combat tag for void/lava/fall credit
        if (victim instanceof Player victimPlayer) {
            combatTags.put(victimPlayer.getUniqueId(), new CombatTag(attacker.getUniqueId(), System.currentTimeMillis()));
        }

        if (glowingProjectile) {
            victim.addPotionEffect(new PotionEffect(PotionEffectType.GLOWING, 100, 0, false, true, true));
        }

        ItemStack mainHand = attacker.getInventory().getItemInMainHand();
        boolean opWeapon = isOP(mainHand);
        boolean godMaceHit = hasGodMace(mainHand);

        if (opWeapon && mainHand.getType().name().contains("SPEAR")) {
            attacker.setCooldown(mainHand.getType(), 0);
        }

        // Shield bypass (God Mace has 1/3 chance to skip stun slam)
        if (victim instanceof Player victimPlayer && victimPlayer.isBlocking()) {
            boolean bypass = bypassProjectile || isShieldBypassWeapon(mainHand);
            if (godMaceHit && Math.random() < (1.0 / 3.0)) {
                bypass = false;
            }
            if (bypass) {
                victimPlayer.clearActiveItem();
                victimPlayer.setCooldown(Material.SHIELD, 100);
                victimPlayer.sendMessage("§c§l[COMBAT] §7Your shield was bypassed!");
                victim.getWorld().playSound(victim.getLocation(), Sound.ITEM_SHIELD_BREAK, 1.0f, 0.5f);
            }
        }

        UUID attackerId = attacker.getUniqueId();
        UUID victimId = victim.getUniqueId();
        Map<UUID, Integer> attackerCombos = playerComboHits.computeIfAbsent(attackerId, k -> new HashMap<>());
        attackerCombos.keySet().removeIf(other -> !other.equals(victimId));
        int combo = attackerCombos.getOrDefault(victimId, 0) + 1;
        attackerCombos.put(victimId, combo);

        double bonusDamage = 0.0;

        if (opWeapon && mainHand.getType().name().endsWith("_SWORD")) {
            double targetHealth = victim.getHealth();
            if (targetHealth < 4.0) bonusDamage += 3.0;
            else if (targetHealth < 6.0) bonusDamage += 2.0;
            else if (targetHealth < 12.0) bonusDamage += 1.0;

            if (combo > 7) bonusDamage += 3.0;
            else if (combo > 5) bonusDamage += 2.0;
            else if (combo > 2) bonusDamage += 1.0;
        }

        if (opWeapon && isAxe(mainHand.getType())) {
            attackerLastTarget.put(attackerId, victimId);
            int newShred = Math.min(95, targetProtectionShredPercent.getOrDefault(victimId, 0) + 5);
            targetProtectionShredPercent.put(victimId, newShred);
            bonusDamage += event.getFinalDamage() * (newShred / 100.0);
            activeBleeds.put(victimId, new BleedState(attackerId));
        } else {
            int currentShred = targetProtectionShredPercent.getOrDefault(victimId, 0);
            if (currentShred > 0) {
                bonusDamage += event.getFinalDamage() * (currentShred / 100.0);
            }
        }

        if (bonusDamage > 0.0) {
            event.setDamage(event.getDamage() + bonusDamage);
        }
    }

    @EventHandler
    public void onPlayerDeath(PlayerDeathEvent event) {
        Player victim = event.getEntity();
        UUID victimId = victim.getUniqueId();
        activeBleeds.remove(victimId);
        targetProtectionShredPercent.remove(victimId);
        playerComboHits.remove(victimId);
        attackerLastTarget.remove(victimId);
        playerAxeBonusHealth.remove(victimId);
        playerOpKillstreaks.remove(victimId);
        applyBountyTabName(victim);

        World world = victim.getWorld();
        Location deathLoc = victim.getLocation();

        for (Player online : Bukkit.getOnlinePlayers()) {
            if (online.getWorld().equals(world) && online.getLocation().distanceSquared(deathLoc) <= 1_000_000.0) {
                online.playSound(deathLoc, Sound.ENTITY_WITHER_SPAWN, 1.0f, 1.0f);
            }
        }

        // Resolve killer via direct killer OR 30s combat tag (void/lava/fall credit)
        Player killer = victim.getKiller();
        long tagWindowMs = Math.max(0L, getConfig().getLong("combat-tag-seconds", 30L)) * 1000L;
        if (killer == null) {
            CombatTag tag = combatTags.remove(victimId);
            if (tag != null && (System.currentTimeMillis() - tag.timestampMs) <= tagWindowMs) {
                killer = Bukkit.getPlayer(tag.attackerId);
            }
        } else {
            combatTags.remove(victimId);
        }

        boolean hadGodMace = false;
        int strippedCount = 0;

        for (ItemStack s : event.getDrops()) {
            if (s == null || s.getType().isAir()) continue;
            if (hasGodMace(s)) {
                hadGodMace = true;
            } else if (isOP(s)) {
                stripAndRollbackOpWeapon(s);
                strippedCount++;
            }
        }
        for (ItemStack s : victim.getInventory().getContents()) {
            if (s == null || s.getType().isAir()) continue;
            if (hasGodMace(s)) {
                hadGodMace = true;
            } else if (isOP(s)) {
                stripAndRollbackOpWeapon(s);
                strippedCount++;
            }
        }

        if (hadGodMace) {
            broadcast("§c§l[GOD MACE TRACKER] §e" + victim.getName()
                    + " §7dropped the §c§lGOD MACE§7! Coordinates: §fX: " + deathLoc.getBlockX()
                    + " Y: " + deathLoc.getBlockY() + " Z: " + deathLoc.getBlockZ());
        }
        if (strippedCount > 0) {
            broadcast("§c§l[INFINITY WEAPONS] §e" + victim.getName() + "§7's OP weapons lost their powers!");
            if (killer != null && !killer.equals(victim)) {
                PlayerStats kStats = getOrCreateStats(killer);
                kStats.opStrips += strippedCount;
            }
            saveSeasonData();
        }

        updatePlayerHealthBonuses(victim);

        if (killer != null && !killer.equals(victim) && !isGraceActive()) {
            // Check 3-hour anti-farm cooldown for SAME victim (0s for different victims!)
            String pairKey = killer.getUniqueId() + ":" + victimId;
            long now = System.currentTimeMillis();
            long antiFarmMs = Math.max(0L, getConfig().getLong("anti-farm.same-victim-cooldown-seconds", 10800L)) * 1000L;
            long lastPairKill = antiFarmPairs.getOrDefault(pairKey, 0L);

            if (antiFarmMs > 0 && (now - lastPairKill) < antiFarmMs) {
                long minsLeft = ((antiFarmMs - (now - lastPairKill)) + 59_999L) / 60_000L;
                killer.sendMessage("§7[InfinityWeapons] Anti-farm: same victim cooldown (§e" + minsLeft + "m §7left).");
                return;
            }
            antiFarmPairs.put(pairKey, now);

            ItemStack killerWeapon = killer.getInventory().getItemInMainHand();
            if (isOP(killerWeapon)) {
                // Season stats + killstreak / bounty
                PlayerStats kStats = getOrCreateStats(killer);
                kStats.opKills++;
                int streak = playerOpKillstreaks.getOrDefault(killer.getUniqueId(), 0) + 1;
                playerOpKillstreaks.put(killer.getUniqueId(), streak);
                int bountyThreshold = Math.max(1, getConfig().getInt("bounty-killstreak", 3));
                if (streak == bountyThreshold) {
                    broadcast("§c§l[BOUNTY] §e" + killer.getName() + " §7is on a §c" + streak + " OP killstreak§7! Hunt them down!");
                }
                applyBountyTabName(killer);

                // OP Axe buff: +1 heart (+2 HP) per kill, capped at 20 hearts total (40 HP)
                if (isAxe(killerWeapon.getType())) {
                    double curBonus = playerAxeBonusHealth.getOrDefault(killer.getUniqueId(), 0.0);
                    double nextBonus = Math.min(MAX_AXE_BONUS_HEALTH, curBonus + 2.0);
                    playerAxeBonusHealth.put(killer.getUniqueId(), nextBonus);
                    updatePlayerHealthBonuses(killer);
                    if (nextBonus > curBonus) {
                        killer.sendMessage("§a§l[OP AXE] §7+1 max heart! (§f" + (int) ((20.0 + nextBonus) / 2.0) + "/20 hearts§7)");
                    }
                }
                saveSeasonData();
            } else if (isWeapon(killerWeapon)) {
                processKillForWeapon(killer, killerWeapon);
            }
        }
    }

    private void stripAndRollbackOpWeapon(ItemStack s) {
        String typeKey = getWeaponCategoryKey(s.getType());
        removeOPStatus(s);
        int curCount = activeOpCounts.getOrDefault(typeKey, 0);
        if (curCount > 0) {
            activeOpCounts.put(typeKey, curCount - 1);
        }
    }

    private void processKillForWeapon(Player killer, ItemStack weapon) {
        String typeKey = getWeaponCategoryKey(weapon.getType());
        boolean isMace = typeKey.equals("mace");
        if (isMace && activeOpCounts.getOrDefault("mace", 0) >= 1) {
            return;
        }

        int currentKills = getIntData(weapon, killCountKey) + 1;
        setIntData(weapon, killCountKey, currentKills);

        int requiredKills = getRequiredKills(typeKey);
        if (currentKills >= requiredKills) {
            makeWeaponOP(weapon, isMace);
            activeOpCounts.put(typeKey, activeOpCounts.getOrDefault(typeKey, 0) + 1);
            saveSeasonData();

            if (isMace) {
                Location obtainLoc = killer.getLocation();
                startGodMaceBossBar(obtainLoc);
                broadcast("§6§l[GOD MACE] §e" + killer.getName()
                        + " §7unlocked the §c§lGOD MACE §7at §fX: " + obtainLoc.getBlockX()
                        + " Y: " + obtainLoc.getBlockY() + " Z: " + obtainLoc.getBlockZ() + "§7! (Tracked for 10 min)");
            } else {
                broadcast("§a§l[INFINITY WEAPONS] §e" + killer.getName()
                        + " §7awakened an OP §e" + weapon.getType().name().replace("_", " ")
                        + " §7(Next " + typeKey + " needs §e" + getRequiredKills(typeKey) + " kills§7)!");
            }
        }
    }

    private void applyBountyTabName(Player player) {
        int streak = playerOpKillstreaks.getOrDefault(player.getUniqueId(), 0);
        int bountyThreshold = Math.max(1, getConfig().getInt("bounty-killstreak", 3));
        if (streak >= bountyThreshold) {
            player.playerListName(Component.text("☠ " + player.getName(), NamedTextColor.RED, TextDecoration.BOLD));
        } else {
            player.playerListName(Component.text(player.getName()));
        }
    }

    private PlayerStats getOrCreateStats(Player p) {
        PlayerStats st = seasonStats.computeIfAbsent(p.getUniqueId(), k -> new PlayerStats(p.getName(), 0, 0));
        st.name = p.getName();
        return st;
    }

    private boolean isGraceActive() {
        return System.currentTimeMillis() < graceEndMs;
    }

    // --- COMMANDS & TAB COMPLETION ---

    @Override
    public boolean onCommand(CommandSender sender, Command command, String label, String[] args) {
        String cmd = command.getName().toLowerCase(Locale.ROOT);

        if (cmd.equals("iw")) {
            return handleIwCommand(sender, args);
        }

        if (!(sender instanceof Player player)) {
            sender.sendMessage("Players only.");
            return true;
        }

        switch (cmd) {
            case "windburst" -> {
                ItemStack item = player.getInventory().getItemInMainHand();
                if (hasGodMace(item)) {
                    int current = item.getEnchantmentLevel(Enchantment.WIND_BURST);
                    int next = (current % 3) + 1;
                    item.addUnsafeEnchantment(Enchantment.WIND_BURST, next);
                    saveEnchantSnapshot(item);
                    player.sendMessage("§b§l[GOD MACE] §7Wind Burst set to level: §e" + next + "/3");
                    player.playSound(player.getLocation(), Sound.BLOCK_NOTE_BLOCK_PLING, 1.0f, 2.0f);
                } else {
                    player.sendMessage("§c§l[GOD MACE] §7Hold the God Mace in your main hand!");
                }
                return true;
            }
            case "stabshot", "nuke", "wither", "dog" -> {
                RodMode mode = RodMode.fromKey(cmd);
                if (mode != null) {
                    playerRodModes.put(player.getUniqueId(), mode);
                    player.sendMessage("§b§l[OP ROD] §7Selected mode: §e" + mode.displayName);
                    player.playSound(player.getLocation(), Sound.UI_BUTTON_CLICK, 0.9f, 1.4f);
                }
                return true;
            }
            case "opfishingrod" -> {
                if (args.length == 0) {
                    UUID uuid = player.getUniqueId();
                    RodMode next = playerRodModes.getOrDefault(uuid, RodMode.STAB_SHOT).next();
                    playerRodModes.put(uuid, next);
                    player.sendMessage("§b§l[OP ROD] §7Selected mode: §e" + next.displayName);
                    player.playSound(player.getLocation(), Sound.UI_BUTTON_CLICK, 0.9f, 1.4f);
                    return true;
                }
                if (args.length >= 3 && args[0].equalsIgnoreCase("cooldown")) {
                    if (!sender.hasPermission("infinityweapons.admin") && !sender.isOp()) {
                        sender.sendMessage("§c[OP ROD] Admin permission required.");
                        return true;
                    }
                    RodMode targetMode = RodMode.fromKey(args[1]);
                    if (targetMode == null) {
                        sender.sendMessage("§cUsage: /opfishingrod cooldown <wither|dog|nuke|stabshot> <ticks>");
                        return true;
                    }
                    try {
                        long ticks = Long.parseLong(args[2]);
                        if (ticks < 0) {
                            sender.sendMessage("§cTicks must be >= 0.");
                            return true;
                        }
                        getConfig().set("rod-cooldowns-ticks." + targetMode.key, ticks);
                        saveConfig();
                        sender.sendMessage("§a[OP ROD] §7Cooldown for §e" + targetMode.displayName + " §7set to §f" + ticks + " ticks §7(" + (ticks / 20.0) + "s).");
                    } catch (NumberFormatException e) {
                        sender.sendMessage("§cInvalid number: " + args[2]);
                    }
                    return true;
                }
                sender.sendMessage("§cUsage: /opfishingrod [cooldown <wither|dog|nuke|stabshot> <ticks>]");
                return true;
            }
        }
        return false;
    }

    private boolean handleIwCommand(CommandSender sender, String[] args) {
        if (args.length == 0 || args[0].equalsIgnoreCase("status")) {
            sender.sendMessage("§6§l[InfinityWeapons v3.0.0 Status]");
            if (isGraceActive()) {
                long mins = ((graceEndMs - System.currentTimeMillis()) + 59_999L) / 60_000L;
                sender.sendMessage("§eGrace period active: §f" + mins + " min left");
            }
            for (String key : List.of("mace", "sword", "axe", "trident", "bow", "crossbow", "spear", "pickaxe", "shovel", "fishing_rod")) {
                int active = activeOpCounts.getOrDefault(key, 0);
                int nextReq = getRequiredKills(key);
                String craftState = craftedOnceTypes.contains(key) ? "§c[crafted]" : "§a[craftable]";
                sender.sendMessage("§7- §f" + key + "§7: active=§e" + active + " §7| next=§b" + nextReq + " kills §7" + craftState);
            }
            if (godMaceBossBar != null) {
                int secs = Math.max(0, (godMaceBossTicksRemaining + 19) / 20);
                sender.sendMessage("§cGod Mace BossBar: §e" + String.format("%02d:%02d", secs / 60, secs % 60));
            }
            return true;
        }

        if (args[0].equalsIgnoreCase("top")) {
            sender.sendMessage("§6§l[InfinityWeapons Season Leaderboard]");
            List<PlayerStats> sorted = new ArrayList<>(seasonStats.values());
            sorted.sort(Comparator.comparingInt((PlayerStats s) -> s.opKills).thenComparingInt(s -> s.opStrips).reversed());
            if (sorted.isEmpty()) {
                sender.sendMessage("§7No OP kills recorded yet.");
                return true;
            }
            int rank = 1;
            for (PlayerStats st : sorted.subList(0, Math.min(10, sorted.size()))) {
                sender.sendMessage("§e#" + rank + " §f" + st.name + " §7— OP Kills: §a" + st.opKills + " §7| Strips: §c" + st.opStrips);
                rank++;
            }
            return true;
        }

        if (args[0].equalsIgnoreCase("grace")) {
            if (!sender.hasPermission("infinityweapons.admin") && !sender.isOp()) {
                sender.sendMessage("§c[InfinityWeapons] Admin permission required.");
                return true;
            }
            if (args.length < 2) {
                sender.sendMessage("§cUsage: /iw grace <minutes>");
                return true;
            }
            try {
                int mins = Integer.parseInt(args[1]);
                if (mins <= 0) {
                    graceEndMs = 0L;
                    broadcast("§a§l[INFINITY WEAPONS] §7Grace period ended! OP crafting and unlocks are now §aENABLED§7.");
                } else {
                    graceEndMs = System.currentTimeMillis() + (mins * 60_000L);
                    broadcast("§e§l[INFINITY WEAPONS] §7Grace period started for §f" + mins + " minute(s)§7! OP crafting & unlocks paused.");
                }
            } catch (NumberFormatException e) {
                sender.sendMessage("§cInvalid number: " + args[1]);
            }
            return true;
        }

        sender.sendMessage("§cUsage: /iw <status|top|grace <minutes>>");
        return true;
    }

    @Override
    public List<String> onTabComplete(CommandSender sender, Command command, String alias, String[] args) {
        String cmd = command.getName().toLowerCase(Locale.ROOT);
        if (cmd.equals("opfishingrod")) {
            if (args.length == 1) return List.of("cooldown");
            if (args.length == 2 && args[0].equalsIgnoreCase("cooldown")) return List.of("stabshot", "nuke", "wither", "dog");
            if (args.length == 3 && args[0].equalsIgnoreCase("cooldown")) return List.of("600", "900", "1200", "1600");
        }
        if (cmd.equals("iw")) {
            if (args.length == 1) return List.of("status", "top", "grace");
            if (args.length == 2 && args[0].equalsIgnoreCase("grace")) return List.of("0", "10", "30", "60");
        }
        return List.of();
    }

    // --- OP WEAPON UPGRADE & AUTO-BOOST ENCHANTS ---

    private void updateOpEnchantmentsForInventory(PlayerInventory inv) {
        for (ItemStack stack : inv.getContents()) {
            if (stack == null || !isOP(stack)) continue;
            boolean isGodMace = hasGodMace(stack);
            restoreOpStyledName(stack);

            Map<String, Integer> snapshot = readEnchantSnapshot(stack);
            Map<Enchantment, Integer> current = new HashMap<>(stack.getEnchantments());
            boolean changed = false;

            for (Map.Entry<Enchantment, Integer> e : current.entrySet()) {
                Enchantment ench = e.getKey();
                String name = ench.getKey().toString();
                int curLvl = e.getValue();
                Integer recordedLvl = snapshot.get(name);

                if (recordedLvl == null || curLvl > recordedLvl) {
                    int boosted = computeOpEnchantLevel(name, curLvl, isGodMace);
                    if (boosted != curLvl) {
                        stack.addUnsafeEnchantment(ench, boosted);
                        changed = true;
                    }
                    snapshot.put(name, boosted);
                }
            }
            if (changed) {
                writeEnchantSnapshot(stack, snapshot);
            } else if (snapshot.isEmpty() && !current.isEmpty()) {
                saveEnchantSnapshot(stack);
            }
        }
    }

    private int computeOpEnchantLevel(String enchantId, int baseLvl, boolean isGodMace) {
        return switch (enchantId) {
            case "minecraft:sharpness" -> Math.min(6, baseLvl + 2); // Capped at Sharpness 6 max!
            case "minecraft:lunge" -> Math.min(3, baseLvl + 2);
            case "minecraft:breach" -> isGodMace ? 3 : baseLvl + 2;
            case "minecraft:density" -> isGodMace ? 5 : baseLvl + 2;
            case "minecraft:wind_burst" -> isGodMace ? Math.min(3, Math.max(1, baseLvl)) : baseLvl + 2;
            default -> isGodMace ? baseLvl * 2 : baseLvl + 2;
        };
    }

    public void makeWeaponOP(ItemStack stack, boolean isGodMace) {
        // Capture existing custom rename BEFORE applying OP formatting!
        if (!isGodMace && stack.hasItemMeta() && stack.getItemMeta().hasDisplayName()) {
            Component curDisplay = stack.getItemMeta().displayName();
            if (curDisplay != null) {
                String plain = PlainTextComponentSerializer.plainText().serialize(curDisplay).trim();
                if (!plain.isEmpty()) {
                    setStringData(stack, customNameKey, plain.toUpperCase(Locale.ROOT));
                }
            }
        }

        Map<Enchantment, Integer> currentEnchants = new HashMap<>(stack.getEnchantments());
        for (Map.Entry<Enchantment, Integer> e : currentEnchants.entrySet()) {
            int newLvl = computeOpEnchantLevel(e.getKey().getKey().toString(), e.getValue(), isGodMace);
            stack.addUnsafeEnchantment(e.getKey(), newLvl);
        }

        if (stack.getType().name().endsWith("_PICKAXE") || stack.getType().name().endsWith("_SHOVEL")) {
            int fortune = stack.getEnchantmentLevel(Enchantment.FORTUNE);
            stack.addUnsafeEnchantment(Enchantment.FORTUNE, Math.max(5, fortune));
        }

        ItemMeta meta = stack.getItemMeta();
        if (meta != null) {
            if (stack.getType().name().contains("SPEAR")) {
                meta.addAttributeModifier(
                        Attribute.ATTACK_SPEED,
                        new AttributeModifier(spearSpeedKey, -0.6667, AttributeModifier.Operation.ADD_NUMBER, EquipmentSlotGroup.MAINHAND)
                );
            }
            if (isGodMace) {
                meta.setUnbreakable(true);
                meta.setItemModel(godMaceModelKey);
                meta.getPersistentDataContainer().set(maceKey, PersistentDataType.BYTE, (byte) 1);
            }
            meta.displayName(buildOpDisplayName(stack, isGodMace));
            meta.getPersistentDataContainer().set(opKey, PersistentDataType.BYTE, (byte) 1);
            stack.setItemMeta(meta);
        }

        if (isGodMace) {
            stack.addUnsafeEnchantment(Enchantment.DENSITY, 5);
            stack.addUnsafeEnchantment(Enchantment.BREACH, 3);
            stack.addUnsafeEnchantment(Enchantment.WIND_BURST, 1);
        }

        saveEnchantSnapshot(stack);
    }

    private void removeOPStatus(ItemStack stack) {
        ItemMeta meta = stack.getItemMeta();
        if (meta == null) return;
        PersistentDataContainer pdc = meta.getPersistentDataContainer();
        pdc.remove(opKey);
        pdc.remove(maceKey);
        pdc.remove(killCountKey); // Reset kill counter cleanly to 0 on death!
        pdc.remove(enchantSnapKey);
        pdc.remove(customNameKey);
        meta.displayName(null);
        meta.setItemModel(null);
        meta.setUnbreakable(false);
        meta.removeAttributeModifier(Attribute.ATTACK_SPEED);
        stack.setItemMeta(meta);
    }

    private void saveEnchantSnapshot(ItemStack stack) {
        Map<String, Integer> map = new HashMap<>();
        for (Map.Entry<Enchantment, Integer> e : stack.getEnchantments().entrySet()) {
            map.put(e.getKey().getKey().toString(), e.getValue());
        }
        writeEnchantSnapshot(stack, map);
    }

    private Map<String, Integer> readEnchantSnapshot(ItemStack stack) {
        Map<String, Integer> map = new HashMap<>();
        String raw = getStringData(stack, enchantSnapKey);
        if (raw.isEmpty()) return map;
        for (String pair : raw.split(",")) {
            String[] kv = pair.split("=");
            if (kv.length == 2) {
                try {
                    map.put(kv[0], Integer.parseInt(kv[1]));
                } catch (NumberFormatException ignored) {
                }
            }
        }
        return map;
    }

    private void writeEnchantSnapshot(ItemStack stack, Map<String, Integer> map) {
        List<String> parts = new ArrayList<>();
        for (Map.Entry<String, Integer> e : map.entrySet()) {
            parts.add(e.getKey() + "=" + e.getValue());
        }
        setStringData(stack, enchantSnapKey, String.join(",", parts));
    }

    // --- HELPERS ---

    private boolean isWeapon(ItemStack stack) {
        if (stack == null || stack.getType().isAir()) return false;
        Material m = stack.getType();
        String n = m.name();
        return n.endsWith("_SWORD") || n.endsWith("_AXE") || n.endsWith("_PICKAXE")
                || n.endsWith("_SHOVEL") || m == Material.TRIDENT || m == Material.MACE
                || n.contains("SPEAR") || m == Material.FISHING_ROD
                || m == Material.BOW || m == Material.CROSSBOW;
    }

    private boolean isAxe(Material m) {
        return m.name().endsWith("_AXE");
    }

    private boolean isShieldBypassWeapon(ItemStack stack) {
        if (hasGodMace(stack)) return true;
        if (!isOP(stack)) return false;
        Material m = stack.getType();
        return m == Material.MACE || m == Material.TRIDENT || m == Material.BOW || m == Material.CROSSBOW;
    }

    private boolean isOP(ItemStack stack) {
        if (stack == null || stack.getType().isAir() || !stack.hasItemMeta()) return false;
        return stack.getItemMeta().getPersistentDataContainer().has(opKey, PersistentDataType.BYTE);
    }

    private boolean hasGodMace(ItemStack stack) {
        if (stack == null || stack.getType().isAir() || !stack.hasItemMeta()) return false;
        return stack.getItemMeta().getPersistentDataContainer().has(maceKey, PersistentDataType.BYTE);
    }

    private int getIntData(ItemStack stack, NamespacedKey key) {
        if (stack == null || !stack.hasItemMeta()) return 0;
        Integer val = stack.getItemMeta().getPersistentDataContainer().get(key, PersistentDataType.INTEGER);
        return val == null ? 0 : val;
    }

    private void setIntData(ItemStack stack, NamespacedKey key, int val) {
        ItemMeta meta = stack.getItemMeta();
        if (meta == null) return;
        meta.getPersistentDataContainer().set(key, PersistentDataType.INTEGER, val);
        stack.setItemMeta(meta);
    }

    private String getStringData(ItemStack stack, NamespacedKey key) {
        if (stack == null || !stack.hasItemMeta()) return "";
        String val = stack.getItemMeta().getPersistentDataContainer().get(key, PersistentDataType.STRING);
        return val == null ? "" : val;
    }

    private void setStringData(ItemStack stack, NamespacedKey key, String val) {
        ItemMeta meta = stack.getItemMeta();
        if (meta == null) return;
        meta.getPersistentDataContainer().set(key, PersistentDataType.STRING, val);
        stack.setItemMeta(meta);
    }

    private void broadcast(String message) {
        Bukkit.getServer().broadcast(Component.text(message));
    }
}
